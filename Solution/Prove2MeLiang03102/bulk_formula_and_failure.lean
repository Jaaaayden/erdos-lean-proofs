/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeLiang03102.bulk_formula_and_failure

/-!
# Proved: Liang's 0.3102 slice with one heap fixed at two: the losing positions, and period five fails

Restates the theorem of `Challenge/Prove2MeLiang03102/bulk_formula_and_failure.lean` (this module does not import it) and proves it
with `Prove2MeLiang03102.bulk_formula_and_failure_proof`.
-/

public section

open Prove2MeLiang03102

open scoped BigOperators

theorem Prove2MeLiang03102.bulk_formula_and_failure :
    (∀ m g : ℕ, 12 ≤ m →
      (¬ winning [2,m,m+g] ↔ (g=2 ∧ (m%4=0 ∨ m%4=1)) ∨ (3 ≤ g ∧ g%5=2))) ∧
    (∀ k : ℕ, 3 ≤ k → ¬ winning [2,4*k+1,4*k+3] ∧ winning [2,4*k+6,4*k+8]) := by
  exact BulkFormula.Prove2MeLiang03102.bulk_formula_and_failure_proof

