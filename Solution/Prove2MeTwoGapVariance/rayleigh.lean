/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeTwoGapVariance.rayleigh

/-!
# Proved: The asymmetric two-gap bound for the Hayashi–Yoshida estimator

Restates the theorem of `Challenge/Prove2MeTwoGapVariance/rayleigh.lean` (this module does not import it) and proves it
with `Prove2MeTwoGapVariance.rayleigh_proof`.
-/

public section

open scoped Classical
open Filter Topology

open Prove2MeTwoGapVariance

theorem Prove2MeTwoGapVariance.rayleigh (ρ b t : ℝ) (hl : -1 < ρ) (hr : ρ < 1)
    (hb : 0 < b) (ht : 0 < t) :
    ∃ x : Coords, normSq x = 1 ∧
      ((1+ρ) + t + ρ/(1+ρ)*t^2) / (1 + t/(2*(1+ρ))) ≤ 2 * form ρ b t x := by
  exact Prove2MeTwoGapVariance.rayleigh_proof ρ b t hl hr hb ht

