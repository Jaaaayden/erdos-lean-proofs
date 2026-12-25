/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeDArcaisDistinctZeros.positive_density_scale

/-!
# Proved: Quantitative location on a set of indices of positive lower density

Restates the theorem of `Challenge/Prove2MeDArcaisDistinctZeros/positive_density_scale.lean` (this module does not import it) and proves it
with `Prove2MeDArcaisDistinctZeros.positive_density_scale_proof`.
-/

public section

-- Lean names the small proofs inside a definition or statement after the module they are in.
-- This gives them public names instead, so that Comparator sees the same names in every copy.
set_option backward.proofsInPublic true

open Prove2MeDArcaisDistinctZeros

open scoped BigOperators

theorem Prove2MeDArcaisDistinctZeros.positive_density_scale :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
      0 < lowerDensity {n : ℕ | 0 < n ∧ ∃ w : ℂ,
        value w n=0 ∧ ‖w‖ ≤ B/(n : ℝ) ∧ δ/(n : ℝ) ≤ w.re} := by
  exact Prove2MeDArcaisDistinctZeros.positive_density_scale_proof

