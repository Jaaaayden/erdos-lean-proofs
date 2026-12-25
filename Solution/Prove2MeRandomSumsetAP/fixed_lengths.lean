/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeRandomSumsetAP.fixed_lengths

/-!
# Proved: Fixed-length progression thresholds in random sumsets

Restates the theorem of `Challenge/Prove2MeRandomSumsetAP/fixed_lengths.lean` (this module does not import it) and proves it
with `Prove2MeRandomSumsetAP.fixed_lengths_proof`.
-/

public section

open Filter

open Prove2MeRandomSumsetAP

theorem Prove2MeRandomSumsetAP.fixed_lengths (k : ℕ) (hk : 4 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, N.Prime → ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |miss N k q - threshold N k q| < ε := by
  exact Prove2MeRandomSumsetAP.fixed_lengths_proof k hk ε he

