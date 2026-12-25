/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeSteinerbergerFlatTorusLength.exact_attainment

/-!
# Proved: Attainment for every continuous periodic function

Restates the theorem of `Challenge/Prove2MeSteinerbergerFlatTorusLength/exact_attainment.lean` (this module does not import it) and proves it
with `Prove2MeSteinerbergerFlatTorusLength.exact_attainment_proof`.
-/

public section

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

theorem Prove2MeSteinerbergerFlatTorusLength.exact_attainment (d : ℕ) (hd : 1 ≤ d) (f : Coordinates d → ℝ) (hf : Continuous f) (hP : Periodic f) :
    ∃ x : Coordinates d, ∃ v : Direction d, Primitive v ∧ Maximizes f x v := by
  exact Prove2MeSteinerbergerFlatTorusLength.exact_attainment_proof d hd f hf hP

