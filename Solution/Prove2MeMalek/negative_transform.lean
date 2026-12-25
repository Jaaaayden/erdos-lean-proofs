/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeMalek.negative_transform

/-!
# Proved: All-degree inequality for the negative endpoint transform

Restates the theorem of `Challenge/Prove2MeMalek/negative_transform.lean` (this module does not import it) and proves it
with `Prove2MeMalek.negative_transform_proof`.
-/

public section

open Prove2MeMalek

open scoped BigOperators

theorem Prove2MeMalek.negative_transform {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DoublyStochastic A) (k : ℕ) (hk : k ≤ n) :
    subpermanents (negativeTransform A) k ≤ subpermanents A k := by
  exact Prove2MeMalek.negative_transform_proof hn A hA k hk

