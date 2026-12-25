/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeTableauLogConcave.two_sided

/-!
# Proved: How often do tableau counts fail log-concavity?

Restates the theorem of `Challenge/Prove2MeTableauLogConcave/two_sided.lean` (this module does not import it) and proves it
with `Prove2MeTableauLogConcave.two_sided_proof`.
-/

public section

open scoped Classical
open Filter Topology

open Prove2MeTableauLogConcave

theorem Prove2MeTableauLogConcave.two_sided :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-C * Real.sqrt n) ≤ rate n ∧ rate n ≤ Real.exp (-c * Real.sqrt n) := by
  exact Prove2MeTableauLogConcave.two_sided_proof

