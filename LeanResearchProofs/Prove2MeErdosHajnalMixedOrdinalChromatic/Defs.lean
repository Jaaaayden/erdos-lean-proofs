/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeErdosHajnalMixedOrdinalChromatic` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeErdosHajnalMixedOrdinalChromatic: copied, `import` lines removed ----
section

namespace Prove2MeErdosHajnalMixedOrdinalChromatic

universe u

def Colorable {V : Type u} (G : SimpleGraph V) (c : Cardinal.{u}) : Prop :=
  ∃ f : V → c.ord.ToType, ∀ u v, G.Adj u v → f u ≠ f v

def ExactColor {V : Type u} (G : SimpleGraph V) (c : Cardinal.{u}) : Prop :=
  Colorable G c ∧ ∀ d : Cardinal.{u}, d < c → ¬ Colorable G d

def inheritedOrder (τ : Ordinal.{u}) (S : Set τ.ToType) : Ordinal.{u} :=
  Ordinal.type ((· < ·) : S → S → Prop)

def OrdinalWitness (τ : Ordinal.{u}) (μ θ : Cardinal.{u}) : Prop :=
  ∃ G : SimpleGraph τ.ToType, ExactColor G θ ∧
    ∀ S : Set τ.ToType, inheritedOrder τ S < τ → Colorable (G.induce S) μ

def CardinalWitness (κ μ θ : Cardinal.{u}) : Prop :=
  ∃ G : SimpleGraph κ.ord.ToType, ExactColor G θ ∧
    ∀ S : Set κ.ord.ToType, Cardinal.mk S < κ → Colorable (G.induce S) μ

end Prove2MeErdosHajnalMixedOrdinalChromatic

end
