/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeHasseCoefficients.cartier_reciprocity

/-!
# Proved: Coefficient reciprocity in the genus-two family of Bogo and Li

Restates the theorem of `Challenge/Prove2MeHasseCoefficients/cartier_reciprocity.lean` (this module does not import it) and proves it
with `Prove2MeHasseCoefficients.cartier_reciprocity_proof`.
-/

public section

open scoped Classical
open Filter Topology

open Prove2MeHasseCoefficients

theorem Prove2MeHasseCoefficients.cartier_reciprocity (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h17 : p ≠ 17) {K : Type*} [Field K] [CharP K p]
    (u : K) (hu : u^2 = u + 4) (k : ℕ) :
    let d := 5*((p-1)/2)
    let c := (family u ^ ((p-1)/2)).coeff k
    (∀ j : ℕ, d < j+k → c.coeff j = 0) ∧
    ∀ j : ℕ, j+k ≤ d → c.coeff j = c.coeff (d-k-j) := by
  exact Prove2MeHasseCoefficients.cartier_reciprocity_proof p hp h2 h17 u hu k

