"""Read catalog.toml and work out each entry's module names and file paths.

Paths are per declaration: `Challenge/<Namespace>/<last>.lean` and so on, where `<last>` is the
declaration's last name component. Two entries that would share a path are an error.
"""
import pathlib
import re
import tomllib

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*$")
RESERVED = {"Defs"}  # module names the generator uses itself


def mod_path(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def load(root: pathlib.Path):
    data = tomllib.loads((root / "catalog.toml").read_text(encoding="utf-8"))
    entries = data["entry"]
    seen = {}
    for e in entries:
        ns, decl = e["namespace"], e["decl"]
        assert decl.startswith(ns + "."), f"{decl} is not in namespace {ns}"
        assert all(IDENT.match(part) for part in ns.split(".")), ns
        e["local"] = decl[len(ns) + 1:]
        e["last"] = last = e["local"].split(".")[-1]
        assert IDENT.match(last) and "'" not in last and last not in RESERVED, f"{decl}: unusable file name {last!r}"
        key = (ns, last)
        assert key not in seen, f"{decl} and {seen[key]} would share the files {ns}/{last}"
        seen[key] = decl
        e["challenge_mod"] = f"Challenge.{ns}.{last}"
        e["solution_mod"] = f"Solution.{ns}.{last}"
        e["proof_mod"] = f"ErdosLeanProofs.{ns}.{last}"
        e["defs_mod"] = f"ErdosLeanProofs.{ns}.Defs"
        e["stem"] = f"{ns.replace('.', '-')}-{last}"
        e.setdefault("port_fixes", [])
        e.setdefault("density", [])
    return data["fc"], entries
