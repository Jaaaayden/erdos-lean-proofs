/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeFractionalGrid.exact_fractional_value

/-!
# Proved: Exact square-grid value with the source parity thresholds

Restates the theorem of `Challenge/Prove2MeFractionalGrid/exact_fractional_value.lean` (this module does not import it) and proves it
with `Prove2MeFractionalGrid.exact_fractional_value_proof`.
-/

public section

open Prove2MeFractionalGrid

open scoped BigOperators

theorem Prove2MeFractionalGrid.exact_fractional_value :
    (∀ n : ℕ, 4 ≤ n → Even n →
      fractional n = (Finset.univ : Finset (Fin (n/2+1))).sup' Finset.univ_nonempty
        (fun t => 2 * ((n : ℝ)^2 - 2*(t.val : ℝ)*(t.val+1)) /
          (2*(n : ℝ)-2*t.val-1))) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n →
      let t := n-1-Nat.sqrt ((n^2-1)/2)
      fractional n = max (checkerboardValue n t) (checkerboardValue n (t+1))) := by
  exact Prove2MeFractionalGrid.exact_fractional_value_proof

