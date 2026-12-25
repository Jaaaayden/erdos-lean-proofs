/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeBigDescentSchurPositivity.all_avoidance_lengths

/-!
# Proved: Nonnegative Schur expansion stable in the number of variables

Restates the theorem of `Challenge/Prove2MeBigDescentSchurPositivity/all_avoidance_lengths.lean` (this module does not import it) and proves it
with `Prove2MeBigDescentSchurPositivity.all_avoidance_lengths_proof`.
-/

public section

open Prove2MeBigDescentSchurPositivity

open scoped BigOperators

theorem Prove2MeBigDescentSchurPositivity.all_avoidance_lengths (n m : ℕ) (hm : 0 < m) :
    ∃ shapes : Finset (List ℕ), (∀ shape ∈ shapes, IsPartition n shape) ∧
      ∃ c : List ℕ → ℕ, ∀ q : ℕ,
        enumerator n m q = ∑ shape ∈ shapes, MvPolynomial.C (c shape) * schur shape q := by
  exact Prove2MeBigDescentSchurPositivity.all_avoidance_lengths_proof n m hm

