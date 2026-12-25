"""Generate the Lean files, Audit.lean and the README's tables from catalog.toml.

Usage: python -X utf8 tools/gen_repo.py <harness repo> <this repo>

For each catalog entry (declaration `<Namespace>.<local name>`, last component `<last>`):
  Challenge/<Namespace>/<last>.lean        statement and definitions (Mathlib only), `sorry`
  ErdosLeanProofs/<Namespace>/<last>.lean  the harness's helper lemmas and proof (`<local>_proof`)
  Solution/<Namespace>/<last>.lean         the Challenge theorem, proved from `<local>_proof`
  comparator/<Namespace>-<last>.json       what Comparator compares
and per namespace ErdosLeanProofs/<Namespace>/Defs.lean, the union of its entries' definitions.
Definition text is copied once from the harness's proof file (a copy of the Formal Conjectures
file), so Challenge and Defs match exactly. Challenge/, Solution/, comparator/ and
ErdosLeanProofs/ are wiped and rewritten: don't edit them by hand.

Entries with a `source` are statements from outside Formal Conjectures; `gen_external.py` writes
their files, from definition modules kept under `sources/`.
"""
import json
import pathlib
import re
import shutil
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import gen_external  # noqa: E402
from catalog import load, mod_path  # noqa: E402

FC_HEADER = """/-
Copyright {year} The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Statement and definitions copied from Formal Conjectures
({fc_file} at commit {commit}); attributes removed.
-/"""

OWN_HEADER = """/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/"""

DENSITY_ORDER = ["partialDensity", "lowerDensity", "HasDensity"]
DENSITY = dict(zip(DENSITY_ORDER, ["""/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard
""", """/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b
""", """/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)
"""]))

GENERATED_DIRS = ["Challenge", "Solution", "comparator", "ErdosLeanProofs"]


def density_block(names):
    if not names:
        return ""
    body = "\n".join(DENSITY[n] for n in DENSITY_ORDER if n in names)
    return "namespace Set\n\nopen Filter\nopen scoped Topology\n\n" + body + "\nend Set\n\n"


def block_with_doc(lines, start):
    """Back up from `start` over attribute lines and one docstring; return its first index."""
    i = start - 1
    while i >= 0 and (lines[i].startswith("@[") or lines[i].startswith("set_option linter")):
        i -= 1
    if i >= 0 and lines[i].rstrip().endswith("-/"):
        while not lines[i].lstrip().startswith("/--"):
            i -= 1
        return i
    return start


def def_text(lines, name):
    pat = re.compile(rf"^(noncomputable )?(def|abbrev) {re.escape(name)}\b")
    idx = next(i for i, l in enumerate(lines) if pat.match(l))
    first = block_with_doc(lines, idx)
    end = idx + 1
    while end < len(lines) and lines[end].strip() and not lines[end].startswith(("/--", "@[", "theorem", "def ", "noncomputable", "abbrev")):
        end += 1
    return "\n".join(lines[first:end]) + "\n"


def preamble(lines):
    """`open` lines and the `namespace` line, in the file's order, after `@[expose] public section`."""
    start = next(i for i, l in enumerate(lines) if l.startswith("@[expose] public section"))
    out, ns = [], None
    for l in lines[start + 1:]:
        if l.startswith("open ") or l.startswith("namespace "):
            out.append(l)
            if l.startswith("namespace "):
                ns = l.split()[1]
        elif l.strip() == "":
            continue
        else:
            break
    return "\n".join(out) + "\n", ns


def theorem_parts(lines, local):
    ref = next(i for i, l in enumerate(lines) if "__harness_ref_" in l and l.startswith("theorem"))
    ref_end = next(i for i in range(ref, len(lines)) if lines[i].rstrip().endswith(":= by sorry"))
    final = next(i for i, l in enumerate(lines) if l.startswith(f"theorem {local} ") or l.rstrip() == f"theorem {local}")
    final_doc = block_with_doc(lines, final)
    stop = next(i for i in range(final, len(lines)) if lines[i].startswith("set_option pp.all true in"))
    helpers = "\n".join(lines[ref_end + 1:final_doc]).strip("\n") + "\n"
    doc = "\n".join(l for l in lines[final_doc:final] if not l.startswith("@[")) + "\n"
    body = lines[final:stop]
    while body and not body[-1].strip():
        body.pop()
    stmt_end = next(i for i, l in enumerate(body) if l.rstrip().endswith(":= by"))
    stmt = "\n".join(body[:stmt_end + 1])
    assert stmt.startswith(f"theorem {local}")
    stmt = stmt[len("theorem "):-len(" := by")]
    proof = "\n".join(body[stmt_end + 1:]) + "\n"
    return helpers, doc, stmt, proof


def replace_between(text, name, body):
    start, end = f"<!-- {name}:start -->", f"<!-- {name}:end -->"
    a, b = text.index(start) + len(start), text.index(end)
    return text[:a] + "\n" + body + text[b:]


def main(harness: pathlib.Path, out: pathlib.Path):
    fc, entries = load(out)

    def write(rel, text):
        path = out / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")

    for d in GENERATED_DIRS:
        shutil.rmtree(out / d, ignore_errors=True)

    namespaces = {}  # ns -> dict(pre, defs {name: text}, density set, header)
    for e in entries:
        if e.get("source"):
            continue  # not from Formal Conjectures: gen_external writes it below
        lines =(harness / e["harness_proof"]).read_text(encoding="utf-8").splitlines()
        pre, ns = preamble(lines)
        assert ns == e["namespace"], f"{e['decl']}: harness file has namespace {ns}"
        defs = {d: def_text(lines, d) for d in e["defs"]}
        helpers, doc, stmt, proof = theorem_parts(lines, e["local"])
        for fix in e["port_fixes"]:
            hits = (helpers + proof).count(fix["old"])
            assert hits == 1, (e["decl"], fix["old"], hits)
            helpers, proof = helpers.replace(fix["old"], fix["new"]), proof.replace(fix["old"], fix["new"])
        year = re.search(r"Copyright (\d{4}) The Formal Conjectures Authors", "\n".join(lines[:5])).group(1)
        header = FC_HEADER.format(fc_file=e["fc_file"], commit=fc["commit"], year=year)
        dens = density_block(e["density"])
        proof_name = e["local"] + "_proof"
        challenge, solution = mod_path(e["challenge_mod"]), mod_path(e["solution_mod"])

        n = namespaces.setdefault(ns, dict(pre=pre, defs={}, density=set(), header=header))
        assert n["pre"] == pre, f"{e['decl']}: opens differ from other {ns} entries"
        for name, text in defs.items():
            assert n["defs"].get(name, text) == text, f"{ns}.{name} differs between entries"
            n["defs"][name] = text
        n["density"] |= set(e["density"])

        write(challenge, f"""{header}
module

public import Mathlib

/-!
# {e['title']}

This is the statement a reader audits. It is
`{e['decl']}` from Formal Conjectures
([`{e['fc_file']}`]({fc['url']}/blob/{fc['commit']}/{e['fc_file']})),
with its definitions{' and the `Set` density definitions it uses (from `FormalConjecturesForMathlib/Data/Set/Density.lean`)' if dens else ''}
copied verbatim so that this file imports only Mathlib. The `category` and `AMS` attributes are
dropped. The proof is in `{solution}`; Comparator checks that it proves exactly this
statement using only the standard axioms.
-/

@[expose] public section

{dens}{pre}
{chr(10).join(defs.values())}
{doc}theorem {stmt} := by
  sorry

end {ns}
""")

        write(mod_path(e["proof_mod"]), f"""{OWN_HEADER}
module

public import {e['defs_mod']}

/-! Proof of `{e['decl']}`, as written by the harness's prover (helper lemmas verbatim). -/

public section

{pre}
{helpers}
{doc}theorem {proof_name}{stmt[len(e['local']):]} := by
{proof}
end {ns}
""")

        write(solution, f"""{OWN_HEADER}
module

public import {e['proof_mod']}

/-!
# Proved: {e['title']}

Restates the theorem of `{challenge}` (this module does not import it) and proves it
with `{ns}.{proof_name}`.
-/

public section

{pre}
{doc}theorem {stmt} := by
  apply {proof_name} <;> assumption

end {ns}
""")

        write(f"comparator/{e['stem']}.json", json.dumps({
            "challenge_module": e["challenge_mod"],
            "solution_module": e["solution_mod"],
            "theorem_names": [e["decl"]],
            "definition_names": [],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        }, indent=2) + "\n")

    ext_namespaces = gen_external.generate(harness, out, entries, fc["sources"], write)
    clash = set(namespaces) & set(ext_namespaces)
    assert not clash, f"namespaces used by both kinds of entry: {clash}"

    uses_density = any(n["density"] for n in namespaces.values())
    for ns, n in namespaces.items():
        dens_import = "public import ErdosLeanProofs.Density\n" if n["density"] else ""
        defs = "\n".join(n["defs"].values())
        write(mod_path(f"ErdosLeanProofs.{ns}.Defs"), f"""{n['header']}
module

public import Mathlib
{dens_import}
/-! Definitions used by the `{ns}` Challenge files, copied from them verbatim. -/

@[expose] public section

{n['pre']}
{defs}
end {ns}
""")

    if uses_density:
        header = FC_HEADER.format(fc_file="FormalConjecturesForMathlib/Data/Set/Density.lean",
                                  commit=fc["commit"], year="2025")
        write("ErdosLeanProofs/Density.lean", f"""{header}
module

public import Mathlib

/-! Natural, partial and lower density of a set, copied verbatim from Formal Conjectures. -/

@[expose] public section

{density_block(DENSITY_ORDER)}""")

    mods = (["ErdosLeanProofs.Density"] if uses_density else []) + \
        [f"ErdosLeanProofs.{ns}.Defs" for ns in [*namespaces, *ext_namespaces]] + [e["proof_mod"] for e in entries]
    write("ErdosLeanProofs.lean", "module\n\n" + "".join(f"public import {m}\n" for m in mods))

    write("Audit.lean", "module\n\n" + "".join(f"import {e['solution_mod']}\n" for e in entries)
          + f"\n/-! Axioms of each advertised theorem. Expect `[propext, Classical.choice, Quot.sound]` "
            f"for all {len(entries)}. -/\n\n" + "".join(f"#print axioms {e['decl']}\n" for e in entries))

    rows = ["| Problem | Declaration | Statement | Source | Statement checked | Earlier proof |",
            "|---|---|---|---|---|---|"]
    lemma_rows = ["| Result | Declaration | Statement | Source | Statement checked | Earlier Lean proof |",
                  "|---|---|---|---|---|---|"]
    for e in entries:
        p = e.get("prior")
        (lemma_rows if e.get("source") else rows).append(
            f"| [{e['problem_label']}]({e['problem_url']}) | `{e['decl']}` | {e['summary']} | "
            f"{e['source_short']} | {'yes (agent)' if e.get('review') else 'not yet'} | "
            + (f"[{p['repo']} #{p['pr']}]({p['url']}), {p['date']} |" if p else "none found |"))
    # proofs also merged into solved-conjectures: a short table, one line each
    merged = [e for e in entries if e.get("upstream_pr")]
    lemma_rows = [r for r in lemma_rows if not any(f"`{e['decl']}`" in r for e in merged)]
    merged_rows = ["| Result | Declaration | Statement | Statement source | Merged in |", "|---|---|---|---|---|"]
    for e in merged:
        src, p = fc["sources"][e["source"]], e.get("prior")
        merged_rows.append(
            f"| [{e['problem_label']}]({e['problem_url']}) | `{e['decl']}` | [{e['summary']}]({e['statement_url']}) | "
            f"{e['source_short'].removeprefix('written proof in solved-conjectures; ')} | "
            f"[#{e['upstream_pr']}]({src['url']}/pull/{e['upstream_pr']})"
            + (f"; earlier Lean proof: [{p['repo']} #{p['pr']}]({p['url']}), {p['date']}" if p else "") + " |")
    readme = (out / "README.md").read_text(encoding="utf-8")
    readme = replace_between(readme, "catalog", "\n".join(rows) + "\n")
    readme = replace_between(readme, "lemmas", "\n".join(lemma_rows) + "\n")
    readme = replace_between(readme, "merged", "\n".join(merged_rows) + "\n")
    held = [f"- `{e['decl']}` ({e['problem_label']}): {e['hold']}" for e in fc["held"]]
    readme = replace_between(readme, "held", "\n".join(held or ["- none"]) + "\n")
    (out / "README.md").write_text(readme, encoding="utf-8", newline="\n")
    print(f"wrote {len(entries)} entries in {len(namespaces) + len(ext_namespaces)} namespaces to {out}")


if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]))
