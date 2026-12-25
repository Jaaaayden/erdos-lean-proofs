/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeErdos23VegaTemplate` Challenge files: the same text as in them. -/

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
