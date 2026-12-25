/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound

/-!
# Proved: Translation planes from spreads: a blocking set meeting every line a bounded number of times

Restates the theorem of `Challenge/Prove2MeErdosBlockingTranslationPlanes/spread_plane_bound.lean` (this module does not import it) and proves it
with `Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound_proof`.
-/

public section

open Prove2MeErdosBlockingTranslationPlanes

open scoped BigOperators

theorem Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound {K : Type*} [Field K] [Fintype K] (p d e : ℕ) (hp : p.Prime)
    (hcard : Fintype.card K=p^d) (hd : 1 ≤ d) (he : 1 ≤ e)
    (S : Finset (Submodule K (Vector K e))) (hS : Spread S) :
    ∃ B : Set (Point S), (∀ D : Direction S, ∀ a : Vector K e,
      1 ≤ Set.ncard (B ∩ projectiveLine D a) ∧
      Set.ncard (B ∩ projectiveLine D a) ≤ bound p d e) ∧
      1 ≤ Set.ncard (B ∩ infinity S) ∧ Set.ncard (B ∩ infinity S) ≤ bound p d e := by
  exact Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound_proof p d e hp hcard hd he S hS

