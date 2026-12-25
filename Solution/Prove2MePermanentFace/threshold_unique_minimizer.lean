/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MePermanentFace.threshold_unique_minimizer

/-!
# Proved: Unique permanent minimizer at and above the threshold

Restates the theorem of `Challenge/Prove2MePermanentFace/threshold_unique_minimizer.lean` (this module does not import it) and proves it
with `Prove2MePermanentFace.threshold_unique_minimizer_proof`.
-/

public section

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
  exact Prove2MePermanentFace.threshold_unique_minimizer_proof m n hm hn hthreshold

