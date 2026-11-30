"""Generate the erdos-lean-proofs repository from the harness's verified proof files.

Usage: python -X utf8 gen_repo.py <harness worktree> <output repo dir>

For each problem it writes, with the definition text shared verbatim between them:
  Challenge/ErdosN.lean            statement surface (Mathlib only), `sorry`
  ErdosLeanProofs/ErdosN/Defs.lean the same definitions, for the proof development
  ErdosLeanProofs/ErdosN/Proof.lean the harness's helper lemmas + proof (renamed `_proof`)
  Solution/ErdosN.lean             restates the Challenge theorem, proved from `_proof`
  comparator/erdosN.json           Comparator config for this problem
"""
import json
import pathlib
import re
import sys

HARNESS = pathlib.Path(sys.argv[1])
OUT = pathlib.Path(sys.argv[2])
FC_COMMIT = "f606af160664c5a10952e9a957b100a1cd45bbeb"  # formal-conjectures main the proofs were verified against (2026-11-27)
FC_URL = "https://github.com/google-deepmind/formal-conjectures"

PROBLEMS = {
    "12": dict(decl="erdos_12.variants.erdos_sarkozy_density_0", defs=["IsGood"],
               density=["partialDensity", "HasDensity"],
               title="Erdős Problem 12: a good set has natural density 0"),
    "357": dict(decl="erdos_357.variants.infinite_set_lower_density", defs=["HasDistinctSums"],
                density=["partialDensity", "lowerDensity"],
                title="Erdős Problem 357: distinct consecutive sums force lower density 0"),
    "413": dict(decl="erdos_413.variants.bigOmega_largest_barrier_lt_100k", defs=["IsBarrier"],
                density=[], title="Erdős Problem 413: the largest Ω-barrier below 10⁵ is 99840"),
    "627": dict(decl="erdos_627.variants.lower", defs=["maxChromaticCliqueRatio"], density=[],
                title="Erdős Problem 627: Erdős's lower bound for the maximum χ/ω ratio"),
    "856": dict(decl="erdos_856.variants.erdos_upper", defs=["HasEqualLcmTuple", "f"], density=[],
                title="Erdős Problem 856: Erdős's upper bound for lcm-pattern-free harmonic sums"),
}

# Edits needed to port a harness proof (Lean v4.33.1 Mathlib) to Lean v4.35.0-rc2 Mathlib.
# Each (old, new) must match exactly once in the proof text.
PORT_FIXES = {
    # Finset.prod_le_prod is now the ordered-monoid lemma; the ordered-semiring one is prod_le_prod₀.
    "856": [("    apply Finset.prod_le_prod\n", "    apply Finset.prod_le_prod₀\n")],
}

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
(FormalConjectures/ErdosProblems/{n}.lean at commit {commit}); attributes removed.
-/"""

OWN_HEADER = """/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/"""

DENSITY_SRC = """/--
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
"""
DENSITY = dict(zip(["partialDensity", "lowerDensity", "HasDensity"], DENSITY_SRC))


def density_block(names):
    if not names:
        return ""
    body = "\n".join(DENSITY[n] for n in ["partialDensity", "lowerDensity", "HasDensity"] if n in names)
    return ("namespace Set\n\nopen Filter\nopen scoped Topology\n\n" + body + "\nend Set\n\n")


def proof_file(n, decl):
    files = list((HARNESS / "results" / "proofs").glob(f"E-hints-erdossolved40__Erdos{n}.{decl}.lean"))
    assert len(files) == 1, (n, files)
    return files[0].read_text(encoding="utf-8").splitlines()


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
    out = []
    ns = None
    for l in lines[start + 1:]:
        if l.startswith("open ") or l.startswith("namespace "):
            out.append(l)
            if l.startswith("namespace "):
                ns = l.split()[1]
        elif l.strip() == "":
            continue
        elif ns is not None:
            break
        else:
            break
    return "\n".join(out) + "\n", ns


def theorem_parts(lines, decl):
    ref = next(i for i, l in enumerate(lines) if "__harness_ref_" in l and l.startswith("theorem"))
    ref_end = next(i for i in range(ref, len(lines)) if lines[i].rstrip().endswith(":= by sorry"))
    final = next(i for i, l in enumerate(lines) if l.startswith(f"theorem {decl}") or l.startswith(f"theorem {decl} "))
    final_doc = block_with_doc(lines, final)
    stop = next(i for i in range(final, len(lines)) if lines[i].startswith("set_option pp.all true in"))
    helpers = "\n".join(lines[ref_end + 1:final_doc]).strip("\n") + "\n"
    doc = "\n".join(l for l in lines[final_doc:final] if not l.startswith("@[")) + "\n"
    body = lines[final:stop]
    while body and not body[-1].strip():
        body.pop()
    # statement = text up to and including the line that ends with ":= by"
    stmt_end = next(i for i, l in enumerate(body) if l.rstrip().endswith(":= by"))
    stmt = "\n".join(body[:stmt_end + 1])
    assert stmt.startswith(f"theorem {decl}")
    stmt = stmt[len("theorem "):-len(" := by")]
    proof = "\n".join(body[stmt_end + 1:]) + "\n"
    return helpers, doc, stmt, proof


def write(path, text):
    path = OUT / path
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def main():
    for n, p in PROBLEMS.items():
        lines = proof_file(n, p["decl"])
        pre, ns = preamble(lines)
        defs = "\n".join(def_text(lines, d) for d in p["defs"])
        helpers, doc, stmt, proof = theorem_parts(lines, p["decl"])
        assert stmt.startswith(p["decl"])
        for old, new in PORT_FIXES.get(n, []):
            hits = (helpers + proof).count(old)
            assert hits == 1, (n, old, hits)
            helpers, proof = helpers.replace(old, new), proof.replace(old, new)
        proof_name = p["decl"] + "_proof"
        dens = density_block(p["density"])
        year = re.search(r"Copyright (\d{4}) The Formal Conjectures Authors", "\n".join(lines[:5])).group(1)
        header = FC_HEADER.format(n=n, commit=FC_COMMIT, year=year)

        write(f"Challenge/Erdos{n}.lean", f"""{header}
module

public import Mathlib

/-!
# {p['title']}

This is the statement a reader audits. It is
`{ns}.{p['decl']}` from Formal Conjectures
([`FormalConjectures/ErdosProblems/{n}.lean`]({FC_URL}/blob/{FC_COMMIT}/FormalConjectures/ErdosProblems/{n}.lean)),
with its definitions{' and the `Set` density definitions it uses (from `FormalConjecturesForMathlib/Data/Set/Density.lean`)' if dens else ''}
copied verbatim so that this file imports only Mathlib. The `category` and `AMS` attributes are
dropped. The proof is in `Solution/Erdos{n}.lean`; Comparator checks that it proves exactly this
statement using only the standard axioms.
-/

@[expose] public section

{dens}{pre}
{defs}
{doc}theorem {stmt} := by
  sorry

end {ns}
""")

        dens_import = "public import ErdosLeanProofs.Density\n" if dens else ""
        write(f"ErdosLeanProofs/Erdos{n}/Defs.lean", f"""{header}
module

public import Mathlib
{dens_import}
/-! Definitions used by `Challenge/Erdos{n}.lean`, copied from it verbatim. -/

@[expose] public section

{pre}
{defs}
end {ns}
""")

        write(f"ErdosLeanProofs/Erdos{n}/Proof.lean", f"""{OWN_HEADER}
module

public import ErdosLeanProofs.Erdos{n}.Defs

/-! Proof of `{ns}.{p['decl']}`, as written by the harness's prover (helper lemmas verbatim). -/

public section

{pre}
{helpers}
{doc}theorem {proof_name}{stmt[len(p['decl']):]} := by
{proof}
end {ns}
""")

        write(f"Solution/Erdos{n}.lean", f"""{OWN_HEADER}
module

public import ErdosLeanProofs.Erdos{n}.Proof

/-!
# Proved: {p['title']}

Restates the theorem of `Challenge/Erdos{n}.lean` (this module does not import it) and proves it
with `{ns}.{proof_name}`.
-/

public section

{pre}
{doc}theorem {stmt} := by
  apply {proof_name} <;> assumption

end {ns}
""")

        write(f"comparator/erdos{n}.json", json.dumps({
            "challenge_module": f"Challenge.Erdos{n}",
            "solution_module": f"Solution.Erdos{n}",
            "theorem_names": [f"{ns}.{p['decl']}"],
            "definition_names": [],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        }, indent=2) + "\n")

    write("ErdosLeanProofs/Density.lean", f"""{FC_HEADER.format(n='*', commit=FC_COMMIT, year='2025').replace('FormalConjectures/ErdosProblems/*.lean', 'FormalConjecturesForMathlib/Data/Set/Density.lean')}
module

public import Mathlib

/-! Natural, partial and lower density of a set, copied verbatim from Formal Conjectures. -/

@[expose] public section

{density_block(['partialDensity', 'lowerDensity', 'HasDensity'])}""")

    mods = ["ErdosLeanProofs.Density"] + [f"ErdosLeanProofs.Erdos{n}.{m}" for n in PROBLEMS for m in ("Defs", "Proof")]
    write("ErdosLeanProofs.lean", "module\n\n" + "".join(f"public import {m}\n" for m in mods))
    print("wrote", OUT)


if __name__ == "__main__":
    main()
