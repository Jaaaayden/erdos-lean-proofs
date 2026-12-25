/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeErdos85AffinePolarityBarrier` Challenge files: the same text as in them. -/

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
