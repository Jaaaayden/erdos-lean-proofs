/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MePermanentFace.cohesive_below_threshold

/-!
# Proved: Full-support minimizer below the threshold

Restates the theorem of `Challenge/Prove2MePermanentFace/cohesive_below_threshold.lean` (this module does not import it) and proves it
with `Prove2MePermanentFace.cohesive_below_threshold_proof`.
-/

public section

open Prove2MePermanentFace

open scoped BigOperators

theorem Prove2MePermanentFace.cohesive_below_threshold (m n : ℕ) (hm : 0 < m) (hn : 1 < n)
    (hthreshold : (n : ℝ) < (m : ℝ) + Real.sqrt m) :
    ∃ A, Face m n A ∧ (∀ i j, Allowed n i j → 0 < A i j) ∧
      ∀ B, Face m n B → Matrix.permanent A ≤ Matrix.permanent B := by
  exact Prove2MePermanentFace.cohesive_below_threshold_proof m n hm hn hthreshold

