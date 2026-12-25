/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeBuilderBlockerGeneralPosition.both_starters

/-!
# Proved: PSPACE-completeness when Builder starts and when Blocker starts

Restates the theorem of `Challenge/Prove2MeBuilderBlockerGeneralPosition/both_starters.lean` (this module does not import it) and proves it
with `Prove2MeBuilderBlockerGeneralPosition.both_starters_proof`.
-/

public section

open Prove2MeBuilderBlockerGeneralPosition

open scoped BigOperators

theorem Prove2MeBuilderBlockerGeneralPosition.both_starters (builderStarts : Bool) : PSPACEComplete (language builderStarts) := by
  exact Prove2MeBuilderBlockerGeneralPosition.both_starters_proof builderStarts

