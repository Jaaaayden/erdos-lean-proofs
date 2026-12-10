# Lean proofs of Erdős problem variants and other research statements

Lean 4 proofs, written by an AI prover, of two kinds of statement:

- **Formal Conjectures statements** from
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) that are marked
  `research solved` but proved there only with `sorry`.
- **Research lemmas** stated in Lean by other people, with a written proof or a paper behind them
  and no Lean proof: Prove2Me missions from
  [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) and open theorems of
  [Formalpedia](https://github.com/prove2me/formalpedia).

Each statement and its definitions are copied from its source. The proofs are checked by Lean's
kernel and by [Comparator](https://github.com/leanprover/comparator). The collection grows as the
harness finds more.

I hope to slowly but surely improve this harness, not only in the hopes of discovering something
cool, but to also just look at and appreciate what's out there in the world of mathematics.
Shockingly, some of these conjectures are quite intuitive to understand despite their immense
complexity to prove.

"This harness" is the automated Lean proving harness that wrote every proof here (see
[How the proofs are made](#how-the-proofs-are-made)).

## Catalog

### Formal Conjectures statements

<!-- catalog:start -->
| Problem | Declaration | Statement | Source | Statement checked | Earlier proof |
|---|---|---|---|---|---|
| [Erdős problem 12](https://www.erdosproblems.com/12) | `Erdos12.erdos_12.variants.erdos_sarkozy_density_0` | A set with no distinct a, b, c such that a ∣ b + c and b, c > a has natural density 0 | Erdős–Sárközy 1970 | yes (agent) | [lefttosolve2/open-math-agents #2761](https://github.com/lefttosolve2/open-math-agents/blob/390f1d0ddbd1aae9fb694cd62e88932ae628da6f/proofs/Erdos12.erdos_12.variants.erdos_sarkozy_density_0.lean), 2026-11-27 |
| [Erdős problem 357](https://www.erdosproblems.com/357) | `Erdos357.erdos_357.variants.infinite_set_lower_density` | A sequence whose consecutive sums are all distinct has lower density 0 | cited in FC as Hegyvári 1986 | not yet | [lefttosolve2/open-math-agents #436](https://github.com/lefttosolve2/open-math-agents/blob/978df88f7644f9b52ee54b524fc7a0f2afc52a73/proofs/Erdos357.erdos_357.variants.infinite_set_lower_density.lean), 2026-11-26 |
| [Erdős problem 413](https://www.erdosproblems.com/413) | `Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k` | The largest Ω-barrier below 10⁵ is 99840 | Selfridge (computation) | not yet | [lefttosolve2/open-math-agents #58](https://github.com/lefttosolve2/open-math-agents/blob/5e8a98ebb43947b764adbb5fd9cd48b376c2f8f8/proofs/Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k.lean), 2026-11-26 |
| [Erdős problem 627](https://www.erdosproblems.com/627) | `Erdos627.erdos_627.variants.lower` | max χ(G)/ω(G) over n-vertex graphs ≥ (1/4 − ε) n / (log₂ n)² | Erdős 1967 | not yet | [lefttosolve2/open-math-agents #964](https://github.com/lefttosolve2/open-math-agents/blob/0e46dd695a39d0de3dcd8357677f2683e813629b/proofs/Erdos627.erdos_627.variants.lower.lean), 2026-11-27 |
| [Erdős problem 856](https://www.erdosproblems.com/856) | `Erdos856.erdos_856.variants.erdos_upper` | f_k(N) ≪ log N / log log N for lcm-pattern-free harmonic sums | Erdős 1970 | yes (agent) | [lefttosolve2/open-math-agents #1907](https://github.com/lefttosolve2/open-math-agents/blob/9a92c7e829cd5720c50ac3ff7bd1d8548d9c138d/proofs/Erdos856.erdos_856.variants.erdos_upper.lean), 2026-11-27 |
<!-- catalog:end -->

These are known results, not new mathematics, and not first formalizations: "Earlier proof" links
proofs of the same declarations that landed first, each checked there against
`type_of% @<declaration>`. Formal Conjectures,
[erdosproblems.com](https://www.erdosproblems.com) and the
[Palomar registry](https://palomar-registry.org) listed none of them (searched 2026-11-29).

### Research lemmas

<!-- lemmas:start -->
| Result | Declaration | Statement | Source | Statement checked | Earlier Lean proof |
|---|---|---|---|---|---|
| [Liang's slice-period conjecture](https://github.com/1337isnot1337/solved-conjectures/tree/c55315795107a6066f6203446ec8d0b6c2398fc2/results/liang-slice-period) | `Prove2MeLiang03102.exact_periods` | In the three-heap slice of game 0.3102 with one heap fixed at two, the least diagonal period is 4 and the least edge period is 5 | written proof in solved-conjectures; conjecture from Liang, arXiv:2611.29198 | yes (agent) | none found |
| [Liang's slice-period conjecture](https://github.com/1337isnot1337/solved-conjectures/tree/c55315795107a6066f6203446ec8d0b6c2398fc2/results/liang-slice-period) | `Prove2MeLiang03102.bulk_formula_and_failure` | For m ≥ 12 the position (2, m, m+g) loses exactly when g = 2 and m ≡ 0, 1 (mod 4), or g ≥ 3 and g ≡ 2 (mod 5); period five fails at arbitrarily large positions | written proof in solved-conjectures; conjecture from Liang, arXiv:2611.29198 | not yet | none found |
| [Multicolor Steiner triple system sail problem](https://github.com/1337isnot1337/solved-conjectures/tree/c55315795107a6066f6203446ec8d0b6c2398fc2/results/multicolor-steiner-sail) | `Prove2MeMulticolorSteinerSails.linear_threshold` | For fixed t there is C with n ≤ C · a^(2 − 2^(−t)) for every linear triple system on n points with independence number at most a and a t-colouring of its blocks with no monochromatic sail | written proof in solved-conjectures; question of Granath–Gyárfás–Hardee–Watson–Wu | yes (agent) | none found |
| [de Berg–Sadhukhan–Spieksma's stable domination threshold](https://github.com/1337isnot1337/solved-conjectures/tree/c55315795107a6066f6203446ec8d0b6c2398fc2/results/de-berg-sadhukhan-spieksma-stable-domination-threshold) | `Prove2MeStableDominationThreshold.degree_two_scheme` | For every ε > 0 a deterministic strategy keeps a dominating set within (1 + ε) of optimum on graphs of maximum degree two, with a number of changes per arrival bounded independently of the graph | written proof in solved-conjectures; question of de Berg–Sadhukhan–Spieksma, arXiv:2412.13358 | yes (agent) | none found |
| [Erdős's bounded blocking-set problem (a case of Erdős problem 1159)](https://github.com/1337isnot1337/solved-conjectures/tree/c55315795107a6066f6203446ec8d0b6c2398fc2/results/erdos-bounded-blocking-set) | `Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound` | For a spread of e-dimensional subspaces of a 2e-dimensional space over a field of order p^d, some point set meets every line of the translation plane at least once and at most a bound depending only on p and e when d ≥ e + 1 | written proof in solved-conjectures; a case of Erdős problem 1159 | yes (agent) | none found |
| [DNNProj.lemma_1 on prove2.me](https://prove2.me/theorems/4ac2783d-09c1-4fa5-bd9e-9a1d1ddded45) | `DNNProj.lemma_1` | Under the paper's standing assumptions, ℱx takes the same value at every optimal solution x of problem (9) | Cui–Liang–Sun–Toh, arXiv:2009.11272v2, Lemma 1 | yes (agent) | none found |
<!-- lemmas:end -->

None of these is new mathematics either: each is a Lean proof of a result its source already
claims. No earlier Lean proof was found on 2026-12-10:

- solved-conjectures listed each of its results as written but not formalized, with no Lean
  module, and no open pull request there touched them.
- GitHub code search found the mission module names only in solved-conjectures' own statement
  files.
- Each Formalpedia statement's page on prove2.me showed it open, with no proof.
- Not checked: the missions' own pages on prove2.me, whose search needs a login.

Five more research lemmas are verified in the harness on Lean v4.33.1 and are not in the table
yet. Four do not build on this repository's newer Mathlib, and one does not pass Comparator:

<!-- held:start -->
- `Prove2MeErdosHajnalVectorColoring.finite_vector_bound` (Erdős–Hajnal–Szemerédi independence-ratio problem): the proof uses Mathlib's positive-semidefinite kernel lemmas (`RKHS.posSemidef_tfae`), which were restated; 4 errors
- `Prove2MeChaudharyKhmiriMazhouda.local_derivative_bound` (Chaudhary–Khmiri–Mazhouda conjecture): at least 7 errors in its 3,808 lines after Mathlib changes
- `NeuralTD.Convergence.lemma_4_5` (NeuralTD.Convergence.lemma_4_5 on prove2.me): at least 7 errors after changes to Mathlib's measure theory (a renamed lemma, instances that are no longer found)
- `QMCBeyondHK.claim_3_3` (QMCBeyondHK.claim_3_3 on prove2.me): it builds and its axioms are standard, but Comparator cannot match it: its definitions include a lemma (`isLowOrder_finite`) whose proof uses `omega`, and the compiled proof names a private helper that differs between the Challenge module and the proof's copy of the definitions
- `QuadBogolyubov.lemma_D_8` (QuadBogolyubov.lemma_D_8 on prove2.me): one of its definitions (`rkOn`) no longer elaborates on the newer Mathlib, so the statement cannot be copied unchanged
<!-- held:end -->

Their catalog entries and definition files are already here; each needs its proof, its source's
definition or this repository's layout adapted first.

The Liang pair is also offered to solved-conjectures itself, as
[pull request 1310](https://github.com/1337isnot1337/solved-conjectures/pull/1310).

## Status boundary

- Each theorem is proved exactly as its source states it, with only the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Other parts of each problem are not claimed.
- Several research lemmas are a part of their result, not the whole of it: the sail bound is a
  supporting lemma, the domination theorem is the degree-two half of a threshold, and the
  blocking-set bound has content only for d ≥ e + 1. Each entry's
  `formalization/<Namespace>-<name>.yaml` says what is and is not covered (`description`,
  `fidelity`).
- The written proofs in solved-conjectures are that repository's own claims; some are marked
  there as awaiting independent review. A Lean proof here settles the Lean statement, not the
  rest of the written argument.
- Whether a statement matches its source is the part Lean cannot check. "Statement checked" says
  whether a separate AI agent compared it with the source. No human has reviewed any yet.
  Details: each entry's `formalization/<Namespace>-<name>.yaml` (`fidelity`, `review`).
- The proofs were found by a model from the statement and its definitions, not derived from the
  papers or the written proofs.

## Layout

For a declaration `<Namespace>.….<name>`:

- `Challenge/<Namespace>/<name>.lean`: the statement and its definitions, importing only Mathlib.
  This is the file to audit.
- `Solution/<Namespace>/<name>.lean`: the same theorem, proved. It does not import the Challenge.
- `ErdosLeanProofs/<Namespace>/<name>.lean`: the proof. `ErdosLeanProofs/<Namespace>/Defs.lean`:
  the definitions that namespace's entries use, copied from the source.
- `comparator/<Namespace>-<name>.json`: what Comparator compares.
  `formalization/<Namespace>-<name>.yaml`: provenance, automation and review metadata
  ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4).
- `sources/<source>/…/Def_*.lean.txt`: the definition modules of the research lemmas, as their
  source has them. They are text files so that nothing compiles them; the Challenge and Defs
  files are generated from them with only the `import` lines removed.

`catalog.toml` lists every entry. `tools/gen_repo.py` (with `tools/gen_external.py` for the
research lemmas) and `tools/gen_meta.py` generate all of the above from it, plus `Audit.lean`,
`ErdosLeanProofs.lean` and the tables in this README, so don't edit those by hand. Challenge and
Defs text come from one source, so the definitions match exactly.
`ErdosLeanProofs/Density.lean` holds Formal Conjectures' `Set` density definitions. The layout
follows [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate), with one Comparator
configuration per entry.

## Adding a proof

1. Prove it with the harness. The accepted file lands in the harness's `results/proofs/`.
2. Check nobody proved it first.
   - Formal Conjectures statement, in the harness:
     `python -I tools/proof_sources.py fetch <dir>`, then
     `python -I tools/prior_proofs.py --decl <declaration> --index <dir>` (eleven sources,
     including open Formal Conjectures PRs).
   - Research lemma: the source's own status (solved-conjectures' `inventory.json`, the
     statement's page on prove2.me) and a GitHub code search for the module name.
   - If someone did, record it under the entry's `[entry.prior]`.
3. Add an `[[entry]]` to `catalog.toml` (copy one of the same kind; the field reference is at the
   top). For a research lemma, also put its definition modules under `sources/<source>/` as
   `.lean.txt`.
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

For the research lemmas, `python tools/check_sources.py <harness repo> .` fetches each source at
its pinned commit and checks that the copied definition modules equal it and that the statement
the harness proved is the one the source states.

## How the proofs are made

Every proof was written by Claude Opus 5.5 (`claude-opus-5-5`, high effort) inside the harness,
from the statement and its definitions. The prover is not given a written proof or a paper, and
has no web access. No human wrote proof code. The harness has prompted the prover in two ways.

**One reply, one revision** (the Formal Conjectures statements above). The prover has no tools.
It gets the Formal Conjectures file and returns a complete proof; the harness compiles it against
a locked copy of the statement and sends back Lean's errors for at most one revision.

**A tooled loop** (the research lemmas). The prover works in sessions of 30 or 45 minutes inside
a workspace, through the harness's own tools and nothing else:

- `check` compiles its proof file exactly as the grader will assemble it.
- `scratch` runs throwaway Lean code after the problem's definitions (`#check`, `exact?`, small
  `#eval`s).
- `search` looks up names in Mathlib.
- File tools read and write flat files in the workspace; notes and drafts carry over between
  sessions.
- `python` runs Python in a sandbox with no network, for searching small cases and for
  generating long mechanical text. Nothing it computes is trusted.

Most research lemmas above took one session of 1 to 12 minutes. The blocking-set proof took a
second session that continued an unfinished file, and the second Liang statement started from the
accepted proof of the first. Each entry's `formalization/*.yaml` gives the sessions, tool calls
and cost.

**Acceptance is the same in both.** The tools only give the prover feedback. A proof counts only
when the harness's verifier, run on the final file, finds the statement unchanged, no `sorry`,
only the standard axioms, and a successful replay of every new declaration through Lean's kernel
in a separate process.

**Porting.** Accepted proofs are ported from Lean v4.33.1 (the toolchain of Formal Conjectures
and of both lemma sources) to v4.35.0-rc2; the edits needed are each entry's `port_fixes` in
`catalog.toml`. The build, the axiom audit and Comparator then check the ported proof here.

## License

Apache-2.0 (`LICENSE`). Statements, definitions and docstrings come from their sources, and
those files keep each source's notice:

- Formal Conjectures: Apache-2.0, © The Formal Conjectures Authors.
- Formalpedia: Apache-2.0, by its contributors on prove2.me, named in each statement's header.
- solved-conjectures: MIT, © 2026 Repository contributors; licence text in
  `third_party/solved-conjectures/LICENSE`.
