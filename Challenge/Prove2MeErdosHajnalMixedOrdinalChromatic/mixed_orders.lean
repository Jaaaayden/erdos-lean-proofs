/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Two successive cardinals and the exact mixed ordinal powers

This is the statement a reader audits. It is `Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/erdos-hajnal-ordinal-square-chromatic/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeErdosHajnalMixedOrdinalChromatic.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeErdosHajnalMixedOrdinalChromatic/mixed_orders.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open Prove2MeErdosHajnalMixedOrdinalChromatic

open scoped BigOperators

theorem Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders (μ : Cardinal) (hμ : Cardinal.aleph0 ≤ μ) (τ : Ordinal)
    (hτ : τ.card=Order.succ (Order.succ μ)) :
    let lambdaCard := Order.succ μ
    let κ := Order.succ lambdaCard
    OrdinalWitness τ μ lambdaCard ↔ CardinalWitness κ μ lambdaCard ∧
      ∃ d e : ℕ, 1 ≤ d ∧ τ=(κ.ord)^d*(lambdaCard.ord)^e := by
  sorry

