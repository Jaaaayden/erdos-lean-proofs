/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeCurrieMorphicWords.all_source_images

/-!
# Proved: Exact complexity and unattained exponent for every listed morphism

Restates the theorem of `Challenge/Prove2MeCurrieMorphicWords/all_source_images.lean` (this module does not import it) and proves it
with `Prove2MeCurrieMorphicWords.all_source_images_proof`.
-/

public section

open Prove2MeCurrieMorphicWords

open scoped BigOperators

theorem Prove2MeCurrieMorphicWords.all_source_images (lam : ℝ) (_hlam : 1<lam ∧ lam<2 ∧ lam^3-2*lam^2+lam-1=0) :
    (∀ h ∈ forwardImages, HasProperties h gamma 0 (2+1/(lam^2-1))) ∧
    (∀ h ∈ reverseImages, HasProperties h gammaReverse 2 (2+1/(lam^2-1))) := by
  exact Prove2MeCurrieMorphicWords.all_source_images_proof lam _hlam

