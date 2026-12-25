/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation

/-!
# Proved: Infinite occurrences of each strict sign at every coefficient index

Restates the theorem of `Challenge/Prove2MeWangYangXiFixedIndexOscillation/fixed_index_oscillation.lean` (this module does not import it) and proves it
with `Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation_proof`.
-/

public section

open Prove2MeWangYangXiFixedIndexOscillation

open scoped BigOperators

theorem Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation (n : ℕ) :
    {r : ℕ | 0 < signedDifference n r}.Infinite ∧
    {r : ℕ | signedDifference n r < 0}.Infinite := by
  exact Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation_proof n

