/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound

/-!
# Proved: Sharp cumulative growth with exponent 7/8 on the two-sphere

Restates the theorem of `Challenge/Prove2MeSteinerbergerSmallAverageNorm/two_sphere_bound.lean` (this module does not import it) and proves it
with `Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound_proof`.
-/

public section

open Prove2MeSteinerbergerSmallAverageNorm

open scoped BigOperators

theorem Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound :
    (∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 2, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        cumulative b N ≤ C*(N : ℝ)^((7 : ℝ)/8)) ∧
    (∀ degree : ℕ → ℕ, ∀ b : ℕ → Poly 2, OrderedEigenbasis degree b →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
        c*(N : ℝ)^((7 : ℝ)/8) ≤ cumulative b N) := by
  exact Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound_proof

