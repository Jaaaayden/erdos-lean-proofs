/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeMulticolorSteinerSails.linear_threshold

/-!
# Proved: Sail-free t-coloured linear triple systems: n ≤ C · a^(2 − 2^(−t))

Restates the theorem of `Challenge/Prove2MeMulticolorSteinerSails/linear_threshold.lean` (this module does not import it) and proves it
with `Prove2MeMulticolorSteinerSails.linear_threshold_proof`.
-/

public section

open Prove2MeMulticolorSteinerSails

open scoped BigOperators

theorem Prove2MeMulticolorSteinerSails.linear_threshold (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n a : ℕ, ∀ F : System n, Linear F →
      (∀ S : Finset (Fin n), (∀ B ∈ F, ¬ B ⊆ S) → S.card ≤ a) →
      ∀ color : Block F → Fin t, sailCount color Finset.univ=0 →
        (n : ℝ) ≤ C*(a : ℝ)^(2-((2 : ℝ)^t)⁻¹) := by
  exact Prove2MeMulticolorSteinerSails.linear_threshold_proof t ht

