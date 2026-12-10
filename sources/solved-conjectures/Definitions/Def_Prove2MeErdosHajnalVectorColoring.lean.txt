import Mathlib

namespace Prove2MeErdosHajnalVectorColoring

def VectorColor {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∃ d : ℕ, ∃ z : V → Fin d → ℝ,
    (∀ v, (∑ i, (z v i)^2)=1) ∧ ∀ u v, G.Adj u v →
      (∑ i, z u i*z v i) ≤ -1/(t-1)

def HallBound {V : Type*} (G : SimpleGraph V) (a : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ T : Finset V, T ⊆ S ∧
    (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧ (S.card : ℝ) ≤ a*T.card

end Prove2MeErdosHajnalVectorColoring
