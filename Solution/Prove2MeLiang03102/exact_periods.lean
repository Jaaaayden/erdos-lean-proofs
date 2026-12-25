/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeLiang03102.exact_periods

/-!
# Proved: Liang's 0.3102 slice with one heap fixed at two: least periods 4 and 5

Restates the theorem of `Challenge/Prove2MeLiang03102/exact_periods.lean` (this module does not import it) and proves it
with `Prove2MeLiang03102.exact_periods_proof`.
-/

public section

open Prove2MeLiang03102

open scoped BigOperators

theorem Prove2MeLiang03102.exact_periods :
    IsLeast {p | 0 < p ∧ DiagonalPeriod p} 4 ∧
    IsLeast {p | 0 < p ∧ EdgePeriod p} 5 := by
  exact Prove2MeLiang03102.exact_periods_proof

