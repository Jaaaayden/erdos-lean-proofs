/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeMalek.proper_degree_equality

/-!
# Proved: Equality for every proper degree at least two

Restates the theorem of `Challenge/Prove2MeMalek/proper_degree_equality.lean` (this module does not import it) and proves it
with `Prove2MeMalek.proper_degree_equality_proof`.
-/

public section

open Prove2MeMalek

open scoped BigOperators

theorem Prove2MeMalek.proper_degree_equality {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k < n) :
    subpermanents (negativeTransform A) k = subpermanents A k ↔
      (∀ i j, A i j = 1 / (n : ℝ)) := by
  exact Prove2MeMalek.proper_degree_equality_proof A hA k hk hkn

