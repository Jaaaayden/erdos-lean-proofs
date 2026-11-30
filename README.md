# Lean proofs of five solved Erdős problem variants

Lean 4 proofs of five statements that
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) marks
`research solved` but proves only with `sorry`. Each statement and its definitions are copied
verbatim from Formal Conjectures. The proofs were written by an AI prover and are checked by
Lean's kernel and by [Comparator](https://github.com/leanprover/comparator).

These are known results from 1967–1986, not new mathematics, and not first formalizations.
[lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) merged earlier
AI-produced proofs of all five declarations on 2026-11-26 and 2026-11-27 (see
[Prior formalizations](#prior-formalizations)). The proofs here were found independently a day or two
later, by a model with no tool or web access. Formal Conjectures,
[erdosproblems.com](https://www.erdosproblems.com) and the
[Palomar registry](https://palomar-registry.org) list no Lean proof of any of the five
(searched 2026-11-29).

| Problem | Theorem (namespace `ErdosN`) | Statement | Source |
|---|---|---|---|
| [12](https://www.erdosproblems.com/12) | `erdos_12.variants.erdos_sarkozy_density_0` | A set with no distinct a, b, c such that a ∣ b + c and b, c > a has natural density 0 | Erdős–Sárközy 1970 |
| [357](https://www.erdosproblems.com/357) | `erdos_357.variants.infinite_set_lower_density` | A sequence whose consecutive sums are all distinct has lower density 0 | cited in FC as Hegyvári 1986 |
| [413](https://www.erdosproblems.com/413) | `erdos_413.variants.bigOmega_largest_barrier_lt_100k` | The largest Ω-barrier below 10⁵ is 99840 | Selfridge (computation) |
| [627](https://www.erdosproblems.com/627) | `erdos_627.variants.lower` | max χ(G)/ω(G) over n-vertex graphs ≥ (1/4 − ε) n / (log₂ n)² | Erdős 1967 |
| [856](https://www.erdosproblems.com/856) | `erdos_856.variants.erdos_upper` | f_k(N) ≪ log N / log log N for lcm-pattern-free harmonic sums | Erdős 1970 |

## Status boundary

- Each theorem is proved exactly as Formal Conjectures states it, with only the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Other parts of each problem are not claimed.
- Whether a statement matches its source is the part Lean cannot check. A separate AI agent
  checked 12 and 856 against the papers: both are faithful. 856's formal bound is slightly
  stronger than Er70's printed o(log N), and matches what Erdős's argument proves. 357, 413 and
  627 have not been checked against their sources. No human has reviewed any of them. Details:
  each problem's `formalization/erdosN.yaml` (`fidelity`, `review`).
- The proofs were found by a model, not derived from the papers. The 856 proof follows Erdős's
  argument; the 12 proof uses the paper's mechanism by a more elementary route; the others
  have not been compared.

## Layout

Each problem `N` has:

- `Challenge/ErdosN.lean`: the statement and its definitions, importing only Mathlib. This is
  the file to audit.
- `Solution/ErdosN.lean`: the same theorem, proved from the development below. It does not
  import the Challenge.
- `ErdosLeanProofs/ErdosN/Defs.lean`: the Challenge's definitions, copied verbatim;
  `ErdosLeanProofs/ErdosN/Proof.lean`: the proof.
- `comparator/erdosN.json`: what Comparator compares; `formalization/erdosN.yaml`: provenance,
  automation and review metadata ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4).

`ErdosLeanProofs/Density.lean` holds the density definitions problems 12 and 357 use, copied
from Formal Conjectures' `FormalConjecturesForMathlib/Data/Set/Density.lean`. `Audit.lean`
prints the five theorems' axioms.

The layout follows [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate),
with one Comparator configuration per problem. `tools/gen_repo.py` generated the Lean files from
the harness's accepted proofs, and `tools/gen_meta.py` generated the metadata. The Challenge, Defs and
Solution text comes from one source, so the definitions match exactly.

## Checking it

Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, Linux:

```text
lake exe cache get
lake build                            # all Challenge, Solution and proof modules
lake env lean Audit.lean              # five lines, each [propext, Classical.choice, Quot.sound]
python3 scripts/check-lean-sources.py # Palomar's module-header and file-size rules
./scripts/verify-comparator.sh        # Comparator on every comparator/*.json (needs bwrap)
ruby scripts/validate-formalization.rb formalization/erdos627.yaml   # per problem
```

Last local run (2026-11-29): build succeeded (8955 jobs), all five axiom lists standard, and
Comparator accepted every configuration with the Lean, NanoDa and con-ron kernels.

## Prior formalizations

Earlier proofs of the same Formal Conjectures declarations, each checked there against
`type_of% @<declaration>`:

| Problem | open-math-agents proof | Merged |
|---|---|---|
| 12 | [`Erdos12…erdos_sarkozy_density_0.lean`](https://github.com/lefttosolve2/open-math-agents/blob/390f1d0ddbd1aae9fb694cd62e88932ae628da6f/proofs/Erdos12.erdos_12.variants.erdos_sarkozy_density_0.lean) | 2026-11-27 (#2761) |
| 357 | [`Erdos357…infinite_set_lower_density.lean`](https://github.com/lefttosolve2/open-math-agents/blob/978df88f7644f9b52ee54b524fc7a0f2afc52a73/proofs/Erdos357.erdos_357.variants.infinite_set_lower_density.lean) | 2026-11-26 (#436) |
| 413 | [`Erdos413…bigOmega_largest_barrier_lt_100k.lean`](https://github.com/lefttosolve2/open-math-agents/blob/5e8a98ebb43947b764adbb5fd9cd48b376c2f8f8/proofs/Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k.lean) | 2026-11-26 (#58) |
| 627 | [`Erdos627…lower.lean`](https://github.com/lefttosolve2/open-math-agents/blob/0e46dd695a39d0de3dcd8357677f2683e813629b/proofs/Erdos627.erdos_627.variants.lower.lean) | 2026-11-27 (#964) |
| 856 | [`Erdos856…erdos_upper.lean`](https://github.com/lefttosolve2/open-math-agents/blob/9a92c7e829cd5720c50ac3ff7bd1d8548d9c138d/proofs/Erdos856.erdos_856.variants.erdos_upper.lean) | 2026-11-27 (#1907) |

They are shorter (33–143 lines, against 233–346 in each `Proof.lean` here). None is in the Palomar registry.

## Submitting to Palomar

Palomar records one Comparator configuration per submission, so each problem is submitted
separately through the [submission form](https://submit.palomar-registry.org/): repository and
full commit SHA, project path `.`, Comparator configuration `comparator/erdosN.json`, metadata
`formalization/erdosN.yaml`. Palomar also judges research interest, and declines "duplicated or
lightly repackaged work"; read its
[policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) first. Each
`formalization/erdosN.yaml` names the earlier open-math-agents proof under
`related_formalizations`.

## How the proofs were made

An automated harness gave Claude Opus 5.5 (`claude-opus-5-5`, high effort, no tools) each
Formal Conjectures file and asked for a complete proof. The harness compiled the reply against
a locked copy of the statement and sent back Lean's errors for at most one revision. It
accepted a proof only with standard axioms and after replaying every new declaration through
Lean's kernel in a separate process. Problems 12 and 627 needed the revision; the others were
accepted on the first call. The proofs were then ported from Lean v4.33.1 (Formal
Conjectures' toolchain) to v4.35.0-rc2. The only change needed was one lemma rename in 856
(`Finset.prod_le_prod` → `Finset.prod_le_prod₀`). No human wrote proof code.

## License

Apache-2.0 (`LICENSE`). Statements, definitions and docstrings are from Formal Conjectures
(Apache-2.0, © The Formal Conjectures Authors), and those files keep its notice.
