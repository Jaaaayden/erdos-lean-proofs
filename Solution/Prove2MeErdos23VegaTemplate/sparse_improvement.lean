/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeErdos23VegaTemplate.sparse_improvement

/-!
# Proved: Improved bound at edge mass at most 4/25

Restates the theorem of `Challenge/Prove2MeErdos23VegaTemplate/sparse_improvement.lean` (this module does not import it) and proves it
with `Prove2MeErdos23VegaTemplate.sparse_improvement_proof`.
-/

public section

open Prove2MeErdos23VegaTemplate

open scoped BigOperators

theorem Prove2MeErdos23VegaTemplate.sparse_improvement {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : OrderedCrown G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (ht : (∑ v, w v)=1)
    (he : badMass G w (fun _ => false) ≤ 4/25) :
    ∃ c : V → Bool, badMass G w c ≤ 399/10000 := by
  exact Prove2MeErdos23VegaTemplate.sparse_improvement_proof G hG w hw ht he

