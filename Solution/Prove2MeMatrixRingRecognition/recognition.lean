/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeMatrixRingRecognition.recognition

/-!
# Proved: Recognizing matrix rings by their commuting graphs

Restates the theorem of `Challenge/Prove2MeMatrixRingRecognition/recognition.lean` (this module does not import it) and proves it
with `Prove2MeMatrixRingRecognition.recognition_proof`.
-/

public section

open Prove2MeMatrixRingRecognition

theorem Prove2MeMatrixRingRecognition.recognition (F : Type*) [Field F] [Finite F] (m : ℕ) (hm : 2 ≤ m)
    (R : Type*) [Ring R] (h : sameGraph R (Matrix (Fin m) (Fin m) F)) :
    Nonempty (R ≃+* Matrix (Fin m) (Fin m) F) := by
  exact Prove2MeMatrixRingRecognition.recognition_proof F m hm R h

