/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeWeightedComplement.weighted_sharp_bound

/-!
# Proved: Sharp weighted inequality and classification below one

Restates the theorem of `Challenge/Prove2MeWeightedComplement/weighted_sharp_bound.lean` (this module does not import it) and proves it
with `Prove2MeWeightedComplement.weighted_sharp_bound_proof`.
-/

public section

open Prove2MeWeightedComplement

open scoped BigOperators

theorem Prove2MeWeightedComplement.weighted_sharp_bound (n : ℕ) (hn : 5 ≤ n) (w : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) :
    let x := algebraicConnectivity w
    let y := algebraicConnectivity (complement w)
    let bound := x+y-2*x*y/(n : ℝ)
    1 ≤ bound ∧ (x < 1 → y < 1 → (bound = 1 ↔ SpectrallyExtreme w)) := by
  exact Prove2MeWeightedComplement.weighted_sharp_bound_proof n hn w hsymm hdiag hw

