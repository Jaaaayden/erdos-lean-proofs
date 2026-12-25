/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# The independent-set cut inequality for Erdős 1033

This is the statement a reader audits. It is `Prove2MeButterflyCut.sharp_cut_bound` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/erdos-1033-triangle-degree-sums/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeButterflyCut.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeButterflyCut/sharp_cut_bound.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeButterflyCut: copied, `import` lines removed ----
section

open scoped Classical

namespace Prove2MeButterflyCut

def coefficient (y : ℝ) : Prop :=
  1.46387722696 < y ∧ y < 1.46387722697 ∧
    384*y^7 + 1744*y^6 - 832*y^5 - 86712*y^4 + 379016*y^3 -
      697963*y^2 + 617212*y - 215708 = 0

noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) : ℝ :=
  ((Finset.univ.filter (G.Adj x)).card : ℝ) / n

end Prove2MeButterflyCut

end

open scoped Classical

open Prove2MeButterflyCut

theorem Prove2MeButterflyCut.sharp_cut_bound {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (ha : A.Nonempty) (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (D y : ℝ) (hy : coefficient y)
    (hD : D = (∑ x ∈ A, deg G x) / A.card) (hlarge : 1 / 2 ≤ D)
    (hcut : ∀ x ∉ A, ∀ z ∉ A, G.Adj x z → deg G x + deg G z ≤ y - D) :
    4 * G.edgeFinset.card ≤ n ^ 2 := by
  sorry

