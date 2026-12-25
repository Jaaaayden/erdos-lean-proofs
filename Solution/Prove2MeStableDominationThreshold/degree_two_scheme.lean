/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeStableDominationThreshold.degree_two_scheme

/-!
# Proved: Dominating set under vertex arrivals at maximum degree two: bounded recourse for every ε

Restates the theorem of `Challenge/Prove2MeStableDominationThreshold/degree_two_scheme.lean` (this module does not import it) and proves it
with `Prove2MeStableDominationThreshold.degree_two_scheme_proof`.
-/

public section

open Prove2MeStableDominationThreshold

open scoped BigOperators

theorem Prove2MeStableDominationThreshold.degree_two_scheme (ε : ℝ) (_hε : 0 < ε) :
    ∃ R : ℕ, ∃ S : Strategy, Approximates S 2 ε ∧
      ∀ n (G : SimpleGraph (Fin (n+1))), BoundedDegree G 2 → recourse S G ≤ R := by
  exact Prove2MeStableDominationThreshold.degree_two_scheme_proof ε _hε

