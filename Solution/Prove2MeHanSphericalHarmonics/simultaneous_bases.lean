/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeHanSphericalHarmonics.simultaneous_bases

/-!
# Proved: Simultaneous strong norm growth for a single choice of bases

Restates the theorem of `Challenge/Prove2MeHanSphericalHarmonics/simultaneous_bases.lean` (this module does not import it) and proves it
with `Prove2MeHanSphericalHarmonics.simultaneous_bases_proof`.
-/

public section

open Prove2MeHanSphericalHarmonics

open scoped BigOperators

theorem Prove2MeHanSphericalHarmonics.simultaneous_bases (n : ℕ) (hn : 2 ≤ n) :
    ∃ size : ℕ → ℕ, ∃ b : ∀ k : ℕ, Fin (size k) → Poly n,
      (∀ k : ℕ, 1 ≤ k → BasisOf k (b k)) ∧
      ∀ p : ENNReal, 2 < p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ k : ℕ, 1 ≤ k → ∀ i : Fin (size k),
          c*(k : ℝ)^(exponent n p) ≤ harmonicNorm (b k i) p ∧
          harmonicNorm (b k i) p ≤ C*(k : ℝ)^(exponent n p) := by
  exact Prove2MeHanSphericalHarmonics.simultaneous_bases_proof n hn

