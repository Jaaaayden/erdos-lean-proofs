/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeRadialDirichlet.positive_kernel

/-!
# Proved: Strict positivity for all positive radii and the continuous value at zero

Restates the theorem of `Challenge/Prove2MeRadialDirichlet/positive_kernel.lean` (this module does not import it) and proves it
with `Prove2MeRadialDirichlet.positive_kernel_proof`.
-/

public section

open Prove2MeRadialDirichlet

open scoped BigOperators

theorem Prove2MeRadialDirichlet.positive_kernel  :
    (∀ x : ℝ, 0 < x → 0 < radialKernel x) ∧
    Filter.Tendsto radialKernel (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  exact Prove2MeRadialDirichlet.positive_kernel_proof

