/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeIntervalRieszCapacityRatios.sharp_ratio

/-!
# Proved: The full one-dimensional range and both equality cases

Restates the theorem of `Challenge/Prove2MeIntervalRieszCapacityRatios/sharp_ratio.lean` (this module does not import it) and proves it
with `Prove2MeIntervalRieszCapacityRatios.sharp_ratio_proof`.
-/

public section

open Prove2MeIntervalRieszCapacityRatios

open scoped BigOperators

theorem Prove2MeIntervalRieszCapacityRatios.sharp_ratio (K : Set ℝ) (hK : IsCompact K) (r s : ℝ)
    (hr : -1 < r) (hrs : r < s) (hs : s < 1) (hcap : 0 < capacity s K) :
    capacity r K / capacity s K ≤ unitRatio r s ∧
    (capacity r K / capacity s K = unitRatio r s ↔
      if 0 < s then ∃ a b : ℝ, a < b ∧ K = Set.Icc a b
      else ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ K ∧
        innerCapacity s (K \ Set.Icc a b) = 0) := by
  exact Prove2MeIntervalRieszCapacityRatios.sharp_ratio_proof K hK r s hr hrs hs hcap

