/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeErdosHajnalVectorColoring.hall_separation

/-!
# Proved: Hall ratio at most 4+ε with growing vector chromatic number

Restates the theorem of `Challenge/Prove2MeErdosHajnalVectorColoring/hall_separation.lean` (this module does not import it) and proves it
with `Prove2MeErdosHajnalVectorColoring.hall_separation_proof`.
-/

public section

open Prove2MeErdosHajnalVectorColoring

open scoped BigOperators

theorem Prove2MeErdosHajnalVectorColoring.hall_separation :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, m ≤ n ∧ ∃ G : SimpleGraph (Fin m), HallBound G (4+ε) ∧
        ∀ t : ℝ, 1 < t → t < c*Real.sqrt (Real.log (Real.log n)) → ¬ VectorColor G t := by
  exact Prove2MeErdosHajnalVectorColoring.hall_separation_proof

