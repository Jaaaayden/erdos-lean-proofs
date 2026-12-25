/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeBKSPackingCutoff.delayed_divergence

/-!
# Proved: Agreement through L and exact divergence at L+1

Restates the theorem of `Challenge/Prove2MeBKSPackingCutoff/delayed_divergence.lean` (this module does not import it) and proves it
with `Prove2MeBKSPackingCutoff.delayed_divergence_proof`.
-/

public section

open Prove2MeBKSPackingCutoff

open scoped BigOperators

theorem Prove2MeBKSPackingCutoff.delayed_divergence (L : ℕ) (hL : 2 ≤ L) :
    let K := 3*L+1
    ∃ P Q : Equiv.Perm (Fin K), Admissible P 3 ∧ Admissible Q 3 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ L → packCount P 3 j=(catalan j)^2 ∧ packCount Q 3 j=(catalan j)^2) ∧
      packCount P 3 (L+1)=(catalan (L+1))^2+(catalan L)^2 ∧
      packCount Q 3 (L+1)=(catalan (L+1))^2 := by
  exact Prove2MeBKSPackingCutoff.delayed_divergence_proof L hL

