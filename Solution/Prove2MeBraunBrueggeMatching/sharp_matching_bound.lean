/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeBraunBrueggeMatching.sharp_matching_bound

/-!
# Proved: Bound and equality at the exact maximum matching size

Restates the theorem of `Challenge/Prove2MeBraunBrueggeMatching/sharp_matching_bound.lean` (this module does not import it) and proves it
with `Prove2MeBraunBrueggeMatching.sharp_matching_bound_proof`.
-/

public section

open Prove2MeBraunBrueggeMatching

open scoped BigOperators

theorem Prove2MeBraunBrueggeMatching.sharp_matching_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (_hG : G.Connected)
    (_hn : 3 ≤ Fintype.card V) :
    let n := Fintype.card V
    let m := matchingNumber G
    let bound := 2^(n-m)+2^m-2
    bound ≤ facetCount G ∧ (bound = facetCount G ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin (n-m)))) := by
  exact Prove2MeBraunBrueggeMatching.sharp_matching_bound_proof G _hG _hn

