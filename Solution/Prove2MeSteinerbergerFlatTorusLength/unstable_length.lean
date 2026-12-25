/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeSteinerbergerFlatTorusLength.unstable_length

/-!
# Proved: Explicit higher-dimensional analytic family with exact growing optimal length

Restates the theorem of `Challenge/Prove2MeSteinerbergerFlatTorusLength/unstable_length.lean` (this module does not import it) and proves it
with `Prove2MeSteinerbergerFlatTorusLength.unstable_length_proof`.
-/

public section

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

theorem Prove2MeSteinerbergerFlatTorusLength.unstable_length (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    let f := family m N
    (∃ x : Coordinates (m+2), ∃ v : Direction (m+2), Primitive v ∧
      Maximizes f x v ∧ |average f x v|=(m : ℝ)+Real.exp (-((N : ℝ)^2)) ∧
      length v=Real.sqrt (1+(N : ℝ)^2)) ∧
    (∀ x : Coordinates (m+2), ∀ v : Direction (m+2), Primitive v → Maximizes f x v →
      Real.sqrt (1+(N : ℝ)^2) ≤ length v) := by
  exact Prove2MeSteinerbergerFlatTorusLength.unstable_length_proof m N hm hN

