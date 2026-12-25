import Mathlib

namespace Prove2MeWeightedComplement

noncomputable def complement {n : ℕ} (w : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => if i = j then 0 else 1-w i j

noncomputable def algebraicConnectivity {n : ℕ} (w : Fin n → Fin n → ℝ) : ℝ :=
  sInf {r | ∃ u : Fin n → ℝ, (∑ i, u i) = 0 ∧ (∑ i, (u i)^2) = 1 ∧
    r = (∑ i, ∑ j, w i j * (u i-u j)^2) / 2}

def SpectrallyExtreme {n : ℕ} (w : Fin n → Fin n → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < w i j ∧ w i j < 1 ∧
    ∀ k, k ≠ i → k ≠ j → w i k = 0 ∧ w j k = 1

end Prove2MeWeightedComplement
