/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeErdosHajnalVectorColoring` Challenge files: the same text as in them. -/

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
