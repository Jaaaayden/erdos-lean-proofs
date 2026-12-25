/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier

/-!
# Proved: Every regular four-cycle-free graph requires superlinear deletion distance

Restates the theorem of `Challenge/Prove2MeErdos85AffinePolarityBarrier/affine_deletion_barrier.lean` (this module does not import it) and proves it
with `Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier_proof`.
-/

public section

-- Lean names the small proofs inside a definition or statement after the module they are in.
-- This gives them public names instead, so that Comparator sees the same names in every copy.
set_option backward.proofsInPublic true

open Prove2MeErdos85AffinePolarityBarrier

open scoped BigOperators

theorem Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier {F : Type*} [Field F] [Fintype F] (k : ℕ) (hF : Fintype.card F=2^k)
    (hq : 1024 ≤ Fintype.card F) (G : SimpleGraph (F × F))
    (hreg : ∀ x, Set.ncard (G.neighborSet x)=Fintype.card F) (hfree : FourCycleFree G) :
    (Fintype.card F : ℝ)^((3 : ℝ)/2)/100 <
      (Set.ncard ((polarity F).edgeSet \ G.edgeSet) : ℝ) := by
  exact Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier_proof k hF hq G hreg hfree

