/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MePermanentFace` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MePermanentFace: copied, `import` lines removed ----
section

namespace Prove2MePermanentFace

def DoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

def Allowed {k : ℕ} (n : ℕ) (i j : Fin k) : Prop :=
  n ≤ i.val ∨ n ≤ j.val ∨ i = j

def Face (m n : ℕ) (A : Matrix (Fin (n+m)) (Fin (n+m)) ℝ) : Prop :=
  DoublyStochastic A ∧ ∀ i j, ¬ Allowed n i j → A i j = 0

noncomputable def boundaryMinimizer (m n : ℕ) :
    Matrix (Fin (n+m)) (Fin (n+m)) ℝ :=
  fun i j => if i.val < n then
    if j.val < n then (if i = j then ((n : ℝ)-m)/n else 0) else 1/n
  else if j.val < n then 1/n else 0

end Prove2MePermanentFace

end
