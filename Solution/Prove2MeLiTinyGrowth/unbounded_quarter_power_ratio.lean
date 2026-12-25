/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio

/-!
# Proved: Unbounded quarter-power normalized tiny term

Restates the theorem of `Challenge/Prove2MeLiTinyGrowth/unbounded_quarter_power_ratio.lean` (this module does not import it) and proves it
with `Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio_proof`.
-/

public section

open Prove2MeLiTinyGrowth

open scoped BigOperators

theorem Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio :
    ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
      C * (n : ℝ)^((1 : ℝ)/4) < ‖tiny n‖ := by
  exact Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio_proof

