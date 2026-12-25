/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeStackSortingPassCount.count_at_most_n_minus_five

/-!
# Proved: Exact formula at every order n≥8

Restates the theorem of `Challenge/Prove2MeStackSortingPassCount/count_at_most_n_minus_five.lean` (this module does not import it) and proves it
with `Prove2MeStackSortingPassCount.count_at_most_n_minus_five_proof`.
-/

public section

open Prove2MeStackSortingPassCount

open scoped BigOperators

theorem Prove2MeStackSortingPassCount.count_at_most_n_minus_five (n : ℕ) (hn : 8 ≤ n) :
    (60 : ℤ) * sortedCount n (n - 5) =
      ((n - 5).factorial : ℤ) * countPolynomial n := by
  exact Prove2MeStackSortingPassCount.count_at_most_n_minus_five_proof n hn

