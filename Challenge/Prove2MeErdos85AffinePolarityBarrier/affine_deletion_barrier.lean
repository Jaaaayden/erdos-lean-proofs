/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Every regular four-cycle-free graph requires superlinear deletion distance

This is the statement a reader audits. It is `Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/erdos-85-four-cycle-threshold/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeErdos85AffinePolarityBarrier.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeErdos85AffinePolarityBarrier/affine_deletion_barrier.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- Lean names the small proofs inside a definition or statement after the module they are in.
-- This gives them public names instead, so that Comparator sees the same names in every copy.
set_option backward.proofsInPublic true

-- ---- Definitions.Def_Prove2MeErdos85AffinePolarityBarrier: copied, `import` lines removed ----
section

namespace Prove2MeErdos85AffinePolarityBarrier

def polarity (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj p q := p ≠ q ∧ p.2+q.2=p.1*q.1
  symm := ⟨by intro p q h; simpa only [ne_comm, add_comm, mul_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def FourCycleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ x : Fin 4 ↪ V, G.Adj (x 0) (x 1) ∧ G.Adj (x 1) (x 2) ∧
    G.Adj (x 2) (x 3) ∧ G.Adj (x 3) (x 0)

end Prove2MeErdos85AffinePolarityBarrier

end

open Prove2MeErdos85AffinePolarityBarrier

open scoped BigOperators

theorem Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier {F : Type*} [Field F] [Fintype F] (k : ℕ) (hF : Fintype.card F=2^k)
    (hq : 1024 ≤ Fintype.card F) (G : SimpleGraph (F × F))
    (hreg : ∀ x, Set.ncard (G.neighborSet x)=Fintype.card F) (hfree : FourCycleFree G) :
    (Fintype.card F : ℝ)^((3 : ℝ)/2)/100 <
      (Set.ncard ((polarity F).edgeSet \ G.edgeSet) : ℝ) := by
  sorry

