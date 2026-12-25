/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeConvexTilingSideAverages.lower_mean

/-!
# Proved: Lower average at most six and infinitely many low-sided polygons

Restates the theorem of `Challenge/Prove2MeConvexTilingSideAverages/lower_mean.lean` (this module does not import it) and proves it
with `Prove2MeConvexTilingSideAverages.lower_mean_proof`.
-/

public section

open Prove2MeConvexTilingSideAverages

open scoped BigOperators

theorem Prove2MeConvexTilingSideAverages.lower_mean (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) :
    (∀ ε : ℝ, 0 < ε → ∀ R₀ : ℝ, 0 < R₀ →
      ∃ R : ℝ, R₀ ≤ R ∧ meanSides T R ≤ 6 + ε) ∧
    (∀ i, ((T.tiles i).extremePoints ℝ).Finite) ∧
    Set.Infinite {i : ℕ | sideCount (T.tiles i) ≤ 6} := by
  exact Prove2MeConvexTilingSideAverages.lower_mean_proof lam mu hlam hmu T

