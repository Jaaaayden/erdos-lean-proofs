/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeMulticolorSteinerSails.random_steiner_density

/-!
# Proved: All colorings and all dense vertex subsets simultaneously

Restates the theorem of `Challenge/Prove2MeMulticolorSteinerSails/random_steiner_density.lean` (this module does not import it) and proves it
with `Prove2MeMulticolorSteinerSails.random_steiner_density_proof`.
-/

public section

open Prove2MeMulticolorSteinerSails

open scoped BigOperators

theorem Prove2MeMulticolorSteinerSails.random_steiner_density (t : ℕ) (ht : 1 ≤ t) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n%6=1 ∨ n%6=3) → 1-ε ≤ goodFraction n t δ c := by
  exact Prove2MeMulticolorSteinerSails.random_steiner_density_proof t ht δ hδ hδ'

