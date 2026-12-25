/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Unique permanent minimizer at and above the threshold

This is the statement a reader audits. It is `Prove2MePermanentFace.threshold_unique_minimizer` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/pula-song-wanless-permanent-threshold/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MePermanentFace.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MePermanentFace/threshold_unique_minimizer.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open Prove2MePermanentFace

open scoped BigOperators

theorem Prove2MePermanentFace.threshold_unique_minimizer (m n : ℕ) (hm : 0 < m) (hn : 1 < n)
    (hthreshold : (m : ℝ) + Real.sqrt m ≤ n) :
    let A₀ := boundaryMinimizer m n
    Face m n A₀ ∧
    Matrix.permanent A₀ =
      ((n.factorial : ℝ) * m.factorial * ((n : ℝ)-m)^(n-m)) /
        ((n-m).factorial * (n : ℝ)^(n+m)) ∧
    ∀ A, Face m n A → Matrix.permanent A₀ ≤ Matrix.permanent A ∧
      (Matrix.permanent A₀ = Matrix.permanent A → A = A₀) := by
  sorry

