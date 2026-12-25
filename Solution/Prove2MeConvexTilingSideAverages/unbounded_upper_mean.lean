/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeConvexTilingSideAverages.unbounded_upper_mean

/-!
# Proved: An admissible tiling with arbitrarily large circular side averages

Restates the theorem of `Challenge/Prove2MeConvexTilingSideAverages/unbounded_upper_mean.lean` (this module does not import it) and proves it
with `Prove2MeConvexTilingSideAverages.unbounded_upper_mean_proof`.
-/

public section

open Prove2MeConvexTilingSideAverages

open scoped BigOperators

theorem Prove2MeConvexTilingSideAverages.unbounded_upper_mean :
    ∃ T : Tiling 1 20, ∀ M R₀ : ℝ, 0 < R₀ →
      ∃ R : ℝ, R₀ ≤ R ∧ M < meanSides T R := by
  exact Prove2MeConvexTilingSideAverages.unbounded_upper_mean_proof

