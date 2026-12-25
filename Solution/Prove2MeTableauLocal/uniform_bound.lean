/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeTableauLocal.uniform_bound

/-!
# Proved: A uniform local limit for tableau major index

Restates the theorem of `Challenge/Prove2MeTableauLocal/uniform_bound.lean` (this module does not import it) and proves it
with `Prove2MeTableauLocal.uniform_bound_proof`.
-/

public section

open scoped Classical
open Filter Topology

open Prove2MeTableauLocal

theorem Prove2MeTableauLocal.uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Diagram, straight s → 0 < sd s → ∀ k : ℤ,
      |((((tabs s).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s).card) -
        Real.exp (-(((k : ℝ) - avg s)^2) / (2 * (sd s)^2)) /
          (Real.sqrt (2 * Real.pi) * sd s)| ≤ C / (sd s * ((s.card - longest s : ℕ) : ℝ)) := by
  exact Prove2MeTableauLocal.uniform_bound_proof

