import Mathlib

namespace Prove2MeMalek

def DoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

abbrev Index (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

noncomputable def subpermanents {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ s : Index n k, ∑ t : Index n k, Matrix.permanent (fun (i j : Fin k) =>
    A (s.val.orderIsoOfFin s.property i) (t.val.orderIsoOfFin t.property j))

noncomputable def negativeTransform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (1 - A i j) / ((n : ℝ)-1)

end Prove2MeMalek
