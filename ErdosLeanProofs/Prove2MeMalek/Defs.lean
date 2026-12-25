/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeMalek` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeMalek: copied, `import` lines removed ----
section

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

end
