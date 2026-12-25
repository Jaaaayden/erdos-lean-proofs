/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeParasharRigidity.triangular

/-!
# Proved: Two triangular rigidity statements for regular principal series

Restates the theorem of `Challenge/Prove2MeParasharRigidity/triangular.lean` (this module does not import it) and proves it
with `Prove2MeParasharRigidity.triangular_proof`.
-/

public section

open scoped Classical
open Filter Topology

open Prove2MeParasharRigidity

theorem Prove2MeParasharRigidity.triangular {n : ℕ} {R : Type*} [CommRing R]
    (c : Fin n → R) (x : Mat n R) :
    (∀ m : Mat n R, upper m → (∀ i, m i i = c i) → bidiag c * x = x * m → upper x) ∧
    ((∀ i j, j ≤ i → (x * bidiag c - bidiag c * x) i j = 0) → upper x) := by
  exact Prove2MeParasharRigidity.triangular_proof c x

