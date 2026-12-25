/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders

/-!
# Proved: Two successive cardinals and the exact mixed ordinal powers

Restates the theorem of `Challenge/Prove2MeErdosHajnalMixedOrdinalChromatic/mixed_orders.lean` (this module does not import it) and proves it
with `Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders_proof`.
-/

public section

open Prove2MeErdosHajnalMixedOrdinalChromatic

open scoped BigOperators

theorem Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders (μ : Cardinal) (hμ : Cardinal.aleph0 ≤ μ) (τ : Ordinal)
    (hτ : τ.card=Order.succ (Order.succ μ)) :
    let lambdaCard := Order.succ μ
    let κ := Order.succ lambdaCard
    OrdinalWitness τ μ lambdaCard ↔ CardinalWitness κ μ lambdaCard ∧
      ∃ d e : ℕ, 1 ≤ d ∧ τ=(κ.ord)^d*(lambdaCard.ord)^e := by
  exact Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders_proof μ hμ τ hτ

