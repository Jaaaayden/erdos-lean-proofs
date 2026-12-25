/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeErdosHajnalMixedOrdinalChromatic.pure_powers

/-!
# Proved: At regular κ only positive finite powers occur

Restates the theorem of `Challenge/Prove2MeErdosHajnalMixedOrdinalChromatic/pure_powers.lean` (this module does not import it) and proves it
with `Prove2MeErdosHajnalMixedOrdinalChromatic.pure_powers_proof`.
-/

public section

open Prove2MeErdosHajnalMixedOrdinalChromatic

open scoped BigOperators

theorem Prove2MeErdosHajnalMixedOrdinalChromatic.pure_powers (μ κ : Cardinal) (hμ : Cardinal.aleph0 ≤ μ) (hκ : μ < κ)
    (hReg : κ.IsRegular) (τ : Ordinal) (hτ : τ.card=κ) :
    OrdinalWitness τ μ κ ↔ CardinalWitness κ μ κ ∧
      ∃ d : ℕ, 1 ≤ d ∧ τ=(κ.ord)^d := by
  exact Prove2MeErdosHajnalMixedOrdinalChromatic.pure_powers_proof μ κ hμ hκ hReg τ hτ

