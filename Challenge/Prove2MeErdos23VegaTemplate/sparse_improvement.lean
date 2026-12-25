/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Improved bound at edge mass at most 4/25

This is the statement a reader audits. It is `Prove2MeErdos23VegaTemplate.sparse_improvement` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/erdos-23-vega/sparse-improvement.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeErdos23VegaTemplate.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeErdos23VegaTemplate/sparse_improvement.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeErdos23VegaTemplate: copied, `import` lines removed ----
section

namespace Prove2MeErdos23VegaTemplate

inductive Label where
  | core (color : Fin 3)
  | a (color : Fin 3)
  | b (color : Fin 3)
  | x
  | y

def Forward (u v : Label) (ru rv : ℕ) : Prop :=
  match u,v with
  | .core i,.core j => j=i+1 ∧ ru < rv
  | .a i,.b j => i ≠ j
  | .a i,.core j => i=j
  | .b i,.core j => i=j
  | .x,.a _ => True
  | .y,.b _ => True
  | .x,.y => True
  | _,_ => False

def OrderedCrown {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ label : V → Label, ∃ rank : V → ℕ, ∀ u v,
    G.Adj u v → Forward (label u) (label v) (rank u) (rank v) ∨
      Forward (label v) (label u) (rank v) (rank u)

noncomputable def badMass {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (c : V → Bool) : ℝ := by
  classical
  exact (∑ u, ∑ v, if G.Adj u v ∧ c u=c v then w u*w v else 0)/2

end Prove2MeErdos23VegaTemplate

end

open Prove2MeErdos23VegaTemplate

open scoped BigOperators

theorem Prove2MeErdos23VegaTemplate.sparse_improvement {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : OrderedCrown G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (ht : (∑ v, w v)=1)
    (he : badMass G w (fun _ => false) ≤ 4/25) :
    ∃ c : V → Bool, badMass G w c ≤ 399/10000 := by
  sorry

