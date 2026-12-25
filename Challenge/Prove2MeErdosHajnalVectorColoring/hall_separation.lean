/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Hall ratio at most 4+ε with growing vector chromatic number

This is the statement a reader audits. It is `Prove2MeErdosHajnalVectorColoring.hall_separation` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/erdos-hajnal-szemeredi-independence/hall-separation.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeErdosHajnalVectorColoring.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeErdosHajnalVectorColoring/hall_separation.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeErdosHajnalVectorColoring: copied, `import` lines removed ----
section

namespace Prove2MeErdosHajnalVectorColoring

def VectorColor {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∃ d : ℕ, ∃ z : V → Fin d → ℝ,
    (∀ v, (∑ i, (z v i)^2)=1) ∧ ∀ u v, G.Adj u v →
      (∑ i, z u i*z v i) ≤ -1/(t-1)

def HallBound {V : Type*} (G : SimpleGraph V) (a : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ T : Finset V, T ⊆ S ∧
    (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧ (S.card : ℝ) ≤ a*T.card

end Prove2MeErdosHajnalVectorColoring

end

open Prove2MeErdosHajnalVectorColoring

open scoped BigOperators

theorem Prove2MeErdosHajnalVectorColoring.hall_separation :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, m ≤ n ∧ ∃ G : SimpleGraph (Fin m), HallBound G (4+ε) ∧
        ∀ t : ℝ, 1 < t → t < c*Real.sqrt (Real.log (Real.log n)) → ¬ VectorColor G t := by
  sorry

