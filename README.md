# Lean proofs of Erdős problem variants and other Formal Conjectures statements

Lean 4 proofs of statements from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) that are marked
`research solved` but proved there only with `sorry`. Each statement and its definitions are copied
verbatim from Formal Conjectures. The proofs were written by an AI prover and are checked by
Lean's kernel and by [Comparator](https://github.com/leanprover/comparator). The collection grows
as the harness finds more.

> I hope to slowly but surely improve this harness, not only in the hopes of discovering something
> cool, but to also just look at and appreciate what's out there in the world of mathematics.
> Shockingly, some of these conjectures are quite intuitive to understand despite their immense
> complexity to prove.
>
> — Jaaaayden

"This harness" is the automated Lean proving harness that wrote every proof here (see
[How the proofs are made](#how-the-proofs-are-made)).

## Catalog

<!-- catalog:start -->
| Problem | Declaration | Statement | Source | Statement checked | Earlier proof |
|---|---|---|---|---|---|
| [Erdős problem 12](https://www.erdosproblems.com/12) | `Erdos12.erdos_12.variants.erdos_sarkozy_density_0` | A set with no distinct a, b, c such that a ∣ b + c and b, c > a has natural density 0 | Erdős–Sárközy 1970 | yes (agent) | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/390f1d0ddbd1aae9fb694cd62e88932ae628da6f/proofs/Erdos12.erdos_12.variants.erdos_sarkozy_density_0.lean), 2026-11-27 |
| [Erdős problem 357](https://www.erdosproblems.com/357) | `Erdos357.erdos_357.variants.infinite_set_lower_density` | A sequence whose consecutive sums are all distinct has lower density 0 | cited in FC as Hegyvári 1986 | not yet | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/978df88f7644f9b52ee54b524fc7a0f2afc52a73/proofs/Erdos357.erdos_357.variants.infinite_set_lower_density.lean), 2026-11-26 |
| [Erdős problem 413](https://www.erdosproblems.com/413) | `Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k` | The largest Ω-barrier below 10⁵ is 99840 | Selfridge (computation) | not yet | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/5e8a98ebb43947b764adbb5fd9cd48b376c2f8f8/proofs/Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k.lean), 2026-11-26 |
| [Erdős problem 627](https://www.erdosproblems.com/627) | `Erdos627.erdos_627.variants.lower` | max χ(G)/ω(G) over n-vertex graphs ≥ (1/4 − ε) n / (log₂ n)² | Erdős 1967 | not yet | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/0e46dd695a39d0de3dcd8357677f2683e813629b/proofs/Erdos627.erdos_627.variants.lower.lean), 2026-11-27 |
| [Erdős problem 856](https://www.erdosproblems.com/856) | `Erdos856.erdos_856.variants.erdos_upper` | f_k(N) ≪ log N / log log N for lcm-pattern-free harmonic sums | Erdős 1970 | yes (agent) | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/9a92c7e829cd5720c50ac3ff7bd1d8548d9c138d/proofs/Erdos856.erdos_856.variants.erdos_upper.lean), 2026-11-27 |
<!-- catalog:end -->

So far these are known results, not new mathematics, and most are not first formalizations:
"Earlier proof" links proofs of the same declarations that landed first (see
[Prior formalizations](#prior-formalizations)). Formal Conjectures,
[erdosproblems.com](https://www.erdosproblems.com) and the
[Palomar registry](https://palomar-registry.org) listed none of them (searched 2026-11-29).

## Status boundary

- Each theorem is proved exactly as Formal Conjectures states it, with only the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Other parts of each problem are not claimed.
- Whether a statement matches its source is the part Lean cannot check. "Statement checked" says
  whether a separate AI agent compared it with the source. No human has reviewed any yet.
  Details: each entry's `formalization/<Namespace>-<name>.yaml` (`fidelity`, `review`).
- The proofs were found by a model from the statement alone, not derived from the papers.

## Layout

For a declaration `<Namespace>.….<name>`:

- `Challenge/<Namespace>/<name>.lean`: the statement and its definitions, importing only Mathlib.
  This is the file to audit.
- `Solution/<Namespace>/<name>.lean`: the same theorem, proved. It does not import the Challenge.
- `ErdosLeanProofs/<Namespace>/<name>.lean`: the proof. `ErdosLeanProofs/<Namespace>/Defs.lean`:
  the definitions that namespace's entries use, copied verbatim.
- `comparator/<Namespace>-<name>.json`: what Comparator compares.
  `formalization/<Namespace>-<name>.yaml`: provenance, automation and review metadata
  ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4).

`catalog.toml` lists every entry. `tools/gen_repo.py` and `tools/gen_meta.py` generate all of the
above from it, plus `Audit.lean`, `ErdosLeanProofs.lean` and the tables in this README, so don't
edit those by hand. Challenge and Defs text come from one source, so the definitions match
exactly. `ErdosLeanProofs/Density.lean` holds Formal Conjectures' `Set` density definitions. The
layout follows [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate), with one
Comparator configuration per entry.

## Adding a proof

1. Prove it with the harness. The accepted file lands in the harness's `results/proofs/`.
2. Check nobody proved it first, in the harness:
   `python -I tools/proof_sources.py fetch <dir>`, then
   `python -I tools/prior_proofs.py --decl <declaration> --index <dir>` (eleven sources, including
   open Formal Conjectures PRs). If someone did, record it under the entry's `[entry.prior]`.
3. Add an `[[entry]]` to `catalog.toml` (copy one; the field reference is at the top).
4. Regenerate: `python tools/gen_repo.py <harness repo> .`, then `python tools/gen_meta.py .`.
5. Run the checks below. If the newer toolchain breaks the proof, add an `[[entry.port_fixes]]`.
6. Open a PR. CI builds everything, audits axioms, runs Comparator on every config and validates
   the metadata.

## Checking it

Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, Linux:

```text
lake exe cache get
lake build                            # all Challenge, Solution and proof modules
lake env lean Audit.lean              # one line per entry, each [propext, Classical.choice, Quot.sound]
python3 scripts/check-lean-sources.py # Palomar's module-header and file-size rules
./scripts/verify-comparator.sh        # Comparator on every comparator/*.json (needs bwrap)
ruby scripts/validate-formalization.rb formalization/Erdos627-lower.yaml   # per entry
```

## Prior formalizations

Earlier proofs of the same Formal Conjectures declarations, each checked there against
`type_of% @<declaration>`:

<!-- prior:start -->
| Declaration | Earlier proof | Merged | Lines there / here |
|---|---|---|---|
| `Erdos12.erdos_12.variants.erdos_sarkozy_density_0` | [lefttosolve2/open-math-agents #2761](https://github.com/lefttosolve2/open-math-agents/blob/390f1d0ddbd1aae9fb694cd62e88932ae628da6f/proofs/Erdos12.erdos_12.variants.erdos_sarkozy_density_0.lean) | 2026-11-27 | 143 / 317 |
| `Erdos357.erdos_357.variants.infinite_set_lower_density` | [lefttosolve2/open-math-agents #436](https://github.com/lefttosolve2/open-math-agents/blob/978df88f7644f9b52ee54b524fc7a0f2afc52a73/proofs/Erdos357.erdos_357.variants.infinite_set_lower_density.lean) | 2026-11-26 | 127 / 233 |
| `Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k` | [lefttosolve2/open-math-agents #58](https://github.com/lefttosolve2/open-math-agents/blob/5e8a98ebb43947b764adbb5fd9cd48b376c2f8f8/proofs/Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k.lean) | 2026-11-26 | 33 / 326 |
| `Erdos627.erdos_627.variants.lower` | [lefttosolve2/open-math-agents #964](https://github.com/lefttosolve2/open-math-agents/blob/0e46dd695a39d0de3dcd8357677f2683e813629b/proofs/Erdos627.erdos_627.variants.lower.lean) | 2026-11-27 | 88 / 346 |
| `Erdos856.erdos_856.variants.erdos_upper` | [lefttosolve2/open-math-agents #1907](https://github.com/lefttosolve2/open-math-agents/blob/9a92c7e829cd5720c50ac3ff7bd1d8548d9c138d/proofs/Erdos856.erdos_856.variants.erdos_upper.lean) | 2026-11-27 | 105 / 269 |
<!-- prior:end -->

## How the proofs are made

The harness gives Claude Opus 5.5 (`claude-opus-5-5`, high effort, no tools) a Formal Conjectures
file and asks for a complete proof. It compiles the reply against a locked copy of the statement
and sends back Lean's errors for at most one revision. It accepts a proof only with standard
axioms, after replaying every new declaration through Lean's kernel in a separate process.
Accepted proofs are then ported from Lean v4.33.1 (Formal Conjectures' toolchain) to v4.35.0-rc2;
the edits needed are each entry's `port_fixes` in `catalog.toml`. No human wrote proof code.

## License

Apache-2.0 (`LICENSE`). Statements, definitions and docstrings are from Formal Conjectures
(Apache-2.0, © The Formal Conjectures Authors), and those files keep its notice.
