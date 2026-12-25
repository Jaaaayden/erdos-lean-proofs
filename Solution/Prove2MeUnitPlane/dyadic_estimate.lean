/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeUnitPlane.dyadic_estimate

/-!
# Proved: A fixed Gaussian interaction approximates the planar unit count

Restates the theorem of `Challenge/Prove2MeUnitPlane/dyadic_estimate.lean` (this module does not import it) and proves it
with `Prove2MeUnitPlane.dyadic_estimate_proof`.
-/

public section

open Filter Prove2MeUnitPlane

theorem Prove2MeUnitPlane.dyadic_estimate :
    (∀ n : ℕ, 2 ≤ n →
      (optimum n : ℝ) - n + 3/2 ≤ dyadic n ∧ dyadic n ≤ (optimum n : ℝ)) ∧
    Tendsto (fun n : ℕ => (optimum n : ℝ) / dyadic n) atTop (nhds 1) := by
  exact Prove2MeUnitPlane.dyadic_estimate_proof

