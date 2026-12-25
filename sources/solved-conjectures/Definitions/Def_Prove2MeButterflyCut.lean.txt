import Mathlib

open scoped Classical

namespace Prove2MeButterflyCut

def coefficient (y : ℝ) : Prop :=
  1.46387722696 < y ∧ y < 1.46387722697 ∧
    384*y^7 + 1744*y^6 - 832*y^5 - 86712*y^4 + 379016*y^3 -
      697963*y^2 + 617212*y - 215708 = 0

noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) : ℝ :=
  ((Finset.univ.filter (G.Adj x)).card : ℝ) / n

end Prove2MeButterflyCut
