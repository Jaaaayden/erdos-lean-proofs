/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeSteinerbergerHyperbolicGeodesics.nonattaining_base_function

/-!
# Proved: Positive unattained supremum, approximated by simple closed geodesics

Restates the theorem of `Challenge/Prove2MeSteinerbergerHyperbolicGeodesics/nonattaining_base_function.lean` (this module does not import it) and proves it
with `Prove2MeSteinerbergerHyperbolicGeodesics.nonattaining_base_function_proof`.
-/

public section

open Prove2MeSteinerbergerHyperbolicGeodesics

open scoped BigOperators

theorem Prove2MeSteinerbergerHyperbolicGeodesics.nonattaining_base_function {Γ : Type*} [Group Γ] [MulAction Γ Half]
    (D : Set Plane) (hΓ : CompactHyperbolicAction Γ) (hD : FundamentalRegion Γ D) :
    ∃ f : Plane → ℝ, SmoothMeanZero Γ D f ∧ ∃ M : ℝ, 0 < M ∧
      (∀ c : ℝ → Half, ∀ T : ℝ, Closed Γ c T → |mean f c T| < M) ∧
      (∀ ε : ℝ, 0 < ε → ∃ c : ℝ → Half, ∃ T : ℝ,
        SimpleClosed Γ c T ∧ M-ε < mean f c T) ∧
      ∀ L : ℝ, 0 < L → ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ → Half, ∀ T : ℝ,
        Closed Γ c T → T ≤ L → |mean f c T| ≤ M-η := by
  exact Prove2MeSteinerbergerHyperbolicGeodesics.nonattaining_base_function_proof D hΓ hD

