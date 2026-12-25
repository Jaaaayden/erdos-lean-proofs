/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeErdosHammerConvexDensities.extremal_density

/-!
# Proved: Minimum limiting density has decay exponent at least one half

Restates the theorem of `Challenge/Prove2MeErdosHammerConvexDensities/extremal_density.lean` (this module does not import it) and proves it
with `Prove2MeErdosHammerConvexDensities.extremal_density_proof`.
-/

public section

open Prove2MeErdosHammerConvexDensities

open scoped BigOperators

theorem Prove2MeErdosHammerConvexDensities.extremal_density :
    (∀ k : ℕ, 3 ≤ k → Filter.Tendsto (extremal k) Filter.atTop (nhds (limitingDensity k))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      limitingDensity k ≤ (2 : ℝ)^(-((1/2-ε)*(k : ℝ)^2)) := by
  exact Prove2MeErdosHammerConvexDensities.extremal_density_proof

