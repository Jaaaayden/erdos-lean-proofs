/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeMobileGeneralPositionComplexity.mobile_cover_complexity

/-!
# Proved: Threshold, prescribed start and completely mobile variants

Restates the theorem of `Challenge/Prove2MeMobileGeneralPositionComplexity/mobile_cover_complexity.lean` (this module does not import it) and proves it
with `Prove2MeMobileGeneralPositionComplexity.mobile_cover_complexity_proof`.
-/

public section

open Prove2MeMobileGeneralPositionComplexity

open scoped BigOperators

theorem Prove2MeMobileGeneralPositionComplexity.mobile_cover_complexity :
    PSPACEComplete thresholdLanguage ∧ PSPACEComplete startLanguage ∧
    PSPACEComplete labelledLanguage := by
  exact Prove2MeMobileGeneralPositionComplexity.mobile_cover_complexity_proof

