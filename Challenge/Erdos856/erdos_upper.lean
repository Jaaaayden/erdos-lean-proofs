/-
Copyright 2026 The Formal Conjectures Authors.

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
(FormalConjectures/ErdosProblems/856.lean at commit f606af160664c5a10952e9a957b100a1cd45bbeb); attributes removed.
-/
module

public import Mathlib

/-!
# Erdős Problem 856: Erdős's upper bound for lcm-pattern-free harmonic sums

This is the statement a reader audits. It is
`Erdos856.erdos_856.variants.erdos_upper` from Formal Conjectures
([`FormalConjectures/ErdosProblems/856.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/856.lean)),
with its definitions
copied verbatim so that this file imports only Mathlib. The `category` and `AMS` attributes are
dropped. The proof is in `Solution/Erdos856/erdos_upper.lean`; Comparator checks that it proves exactly this
statement using only the standard axioms.
-/

@[expose] public section

open Filter Asymptotics
namespace Erdos856

/-- A finite set `A` of natural numbers contains `k` distinct elements with the same pairwise least
common multiple: there is a subset `S ⊆ A` of size `k` and a number `L` such that
`lcm a b = L` for all distinct `a, b ∈ S`. -/
def HasEqualLcmTuple (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧ ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L

/-- $f_k(N)$ is the maximum of $\sum_{n \in A} 1/n$ over all $A \subseteq \{1, \ldots, N\}$ that
contain no `k` distinct elements with the same pairwise least common multiple.

The set of values is finite and contains `0` (for `A = ∅`) when `k ≥ 1`, so the `sSup` is a
maximum. -/
noncomputable def f (k N : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
    s = ∑ n ∈ A, (n : ℝ)⁻¹}

/--
Erdős [Er70, p. 127] notes that
$$f_k(N) \ll \frac{\log N}{\log\log N}.$$

The implied constant depends on $k$.
-/
theorem erdos_856.variants.erdos_upper (k : ℕ) (hk : 3 ≤ k) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, f k N ≤ C * (Real.log N / Real.log (Real.log N)) := by
  sorry

end Erdos856
