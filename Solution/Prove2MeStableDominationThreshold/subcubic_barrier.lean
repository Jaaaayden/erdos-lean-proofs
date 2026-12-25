/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeStableDominationThreshold.subcubic_barrier

/-!
# Proved: Linear recourse at a fixed tolerance on bipartite subcubic inputs

Restates the theorem of `Challenge/Prove2MeStableDominationThreshold/subcubic_barrier.lean` (this module does not import it) and proves it
with `Prove2MeStableDominationThreshold.subcubic_barrier_proof`.
-/

public section

open Prove2MeStableDominationThreshold

open scoped BigOperators

theorem Prove2MeStableDominationThreshold.subcubic_barrier :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ S : Strategy,
      (∀ n (G : SimpleGraph (Fin n)), BoundedDegree G 3 → G.IsBipartite →
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ (1+ε)*optimum G) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n+1 ∧ ∃ G : SimpleGraph (Fin (n+1)),
        BoundedDegree G 3 ∧ G.IsBipartite ∧ c*((n+1 : ℕ) : ℝ) ≤ (recourse S G : ℝ) := by
  exact Prove2MeStableDominationThreshold.subcubic_barrier_proof

