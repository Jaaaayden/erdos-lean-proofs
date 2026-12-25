/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeButterflyCut.sharp_cut_bound

/-!
# Proved: The independent-set cut inequality for Erdős 1033

Restates the theorem of `Challenge/Prove2MeButterflyCut/sharp_cut_bound.lean` (this module does not import it) and proves it
with `Prove2MeButterflyCut.sharp_cut_bound_proof`.
-/

public section

open scoped Classical

open Prove2MeButterflyCut

theorem Prove2MeButterflyCut.sharp_cut_bound {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (ha : A.Nonempty) (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (D y : ℝ) (hy : coefficient y)
    (hD : D = (∑ x ∈ A, deg G x) / A.card) (hlarge : 1 / 2 ≤ D)
    (hcut : ∀ x ∉ A, ∀ z ∉ A, G.Adj x z → deg G x + deg G z ≤ y - D) :
    4 * G.edgeFinset.card ≤ n ^ 2 := by
  exact Prove2MeButterflyCut.sharp_cut_bound_proof G A ha hi D y hy hD hlarge hcut

