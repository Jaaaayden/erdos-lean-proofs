/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeSteinerbergerDelayPeriods.all_nonresonant_periods

/-!
# Proved: Smooth counterexamples at every nonresonant period

Restates the theorem of `Challenge/Prove2MeSteinerbergerDelayPeriods/all_nonresonant_periods.lean` (this module does not import it) and proves it
with `Prove2MeSteinerbergerDelayPeriods.all_nonresonant_periods_proof`.
-/

public section

open Prove2MeSteinerbergerDelayPeriods

open scoped BigOperators

theorem Prove2MeSteinerbergerDelayPeriods.all_nonresonant_periods (T : ℝ) (hT : 0 < T) (hNR : ¬ Resonant T) :
    ∃ f : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧
      IsLeast {s | 0 < s ∧ Function.Periodic f s} T ∧
      (∃ x, f x < 0) ∧ (∃ x, 0 < f x) ∧ (∫ x in (0 : ℝ)..T, f x)=0 ∧
      OneSided f ∧ ¬ Sinusoid f ∧
      Set.ncard {x | x ∈ Set.Ico 0 T ∧ f x=0}=2 ∧
      ∀ x, f x=0 → deriv f x ≠ 0 := by
  exact Prove2MeSteinerbergerDelayPeriods.all_nonresonant_periods_proof T hT hNR

