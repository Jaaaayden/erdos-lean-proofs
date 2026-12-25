"""Compare the copied definitions and statements with their sources at the pinned commits.

Usage: python -X utf8 tools/check_sources.py <harness repo> <this repo>

For every catalog entry with a `source` (held ones included):
  - each definition module under sources/<key>/ must equal the source's file at the pinned commit,
    from its first `import` line on (Formalpedia's header comments change with its website);
  - the statement the harness proved must occur in the source's statement file, ignoring
    whitespace.
Needs network access to raw.githubusercontent.com. Exits 1 on any difference.
"""
import concurrent.futures
import functools
import pathlib
import re
import sys
import time
import tomllib
import urllib.error
import urllib.request

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from catalog import mod_path  # noqa: E402
from gen_external import parts  # noqa: E402


def raw_url(src, rel):
    repo = src["url"].removeprefix("https://github.com/")
    return f"https://raw.githubusercontent.com/{repo}/{src['commit']}/{src['prefix']}/{rel}"


@functools.cache
def download(url):
    """The file at `url`; the server's own errors (5xx) and dropped connections are retried."""
    for wait in (1, 3, 9, 20, 40, None):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "check-sources"}), timeout=60) as r:
                return r.read().decode("utf-8").replace("\r\n", "\n")
        except (urllib.error.URLError, TimeoutError) as error:
            if wait is None or getattr(error, "code", 500) < 500:
                raise
            time.sleep(wait)


def fetch(src, rel):
    return download(raw_url(src, rel))


def code(text):
    """The file from its first `import` line on."""
    lines = text.splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith("import "))
    return "\n".join(lines[start:]).strip()


def squash(text):
    return re.sub(r"\s+", " ", text).strip()


def main(harness: pathlib.Path, out: pathlib.Path):
    data = tomllib.loads((out / "catalog.toml").read_text(encoding="utf-8"))
    external = [(data["sources"][e["source"]], e) for e in data["entry"] if e.get("source")]
    urls = {raw_url(s, rel) for s, e in external for rel in [*map(mod_path, e["def_modules"]), e["statement_file"]]}
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        list(pool.map(download, urls))  # fills the cache; an error is raised here
    bad, seen = 0, set()
    for e in data["entry"]:
        if not e.get("source"):
            continue
        src = data["sources"][e["source"]]
        for module in e["def_modules"]:
            if module in seen:
                continue
            seen.add(module)
            mine = (out / src["dir"] / (mod_path(module) + ".txt")).read_text(encoding="utf-8")
            same = code(mine) == code(fetch(src, mod_path(module)))
            bad += not same
            print("same  " if same else "DIFFER", module)
        p = parts((harness / e["harness_proof"]).read_text(encoding="utf-8").splitlines())
        local = e["decl"].split(".")[-1]
        stmt = squash(p["stmt"])
        stmt = stmt[stmt.index(local) + len(local):]  # the signature after the theorem's name
        theirs = squash(fetch(src, e["statement_file"]))
        found = stmt in theirs
        bad += not found
        print("found " if found else "ABSENT", f"statement of {e['decl']} in {e['statement_file']}")
    print("all sources match" if not bad else f"{bad} difference(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])))
