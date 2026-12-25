/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeButterflyCut` Challenge files: the same text as in them. -/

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
