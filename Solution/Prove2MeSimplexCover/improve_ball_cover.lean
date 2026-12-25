/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeSimplexCover.improve_ball_cover

/-!
# Proved: Beating the simplex diameter in every dimension at least five

Restates the theorem of `Challenge/Prove2MeSimplexCover/improve_ball_cover.lean` (this module does not import it) and proves it
with `Prove2MeSimplexCover.improve_ball_cover_proof`.
-/

public section

open scoped Classical

open Prove2MeSimplexCover

theorem Prove2MeSimplexCover.improve_ball_cover (n : ℕ) (hn : 5 ≤ n) :
    ∃ d : ℝ, 0 ≤ d ∧ d < benchmark n ∧
      ∃ C : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)),
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 → ∃ i, x ∈ C i) ∧
        ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ d := by
  exact Prove2MeSimplexCover.improve_ball_cover_proof n hn

