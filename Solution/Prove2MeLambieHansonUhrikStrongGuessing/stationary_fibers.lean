/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeLambieHansonUhrikStrongGuessing.stationary_fibers

/-!
# Proved: A single ladder system works for every bounded-parameter sequence and coloring

Restates the theorem of `Challenge/Prove2MeLambieHansonUhrikStrongGuessing/stationary_fibers.lean` (this module does not import it) and proves it
with `Prove2MeLambieHansonUhrikStrongGuessing.stationary_fibers_proof`.
-/

public section

open Prove2MeLambieHansonUhrikStrongGuessing

open scoped BigOperators

theorem Prove2MeLambieHansonUhrikStrongGuessing.stationary_fibers :
    ∃ C : O → ℕ → O, LadderSystem C ∧
    ∀ width : ℕ → ℕ, ∀ words : ℕ → List Bool, ValidTypes width words → BoundedTypes words →
      ∀ color : O → ℕ, ∃ k : ℕ, ∃ A B : Set O, Stationary A ∧ Stationary B ∧ Disjoint A B ∧
        ∃ a b : Fin (width k) → O,
          (∀ α ∈ A, Limit α ∧ color α=k ∧ ∀ i : Fin (width k), C α i.val=a i) ∧
          (∀ β ∈ B, Limit β ∧ color β=k ∧ ∀ i : Fin (width k), C β i.val=b i) ∧
          (Interleaves a b (words k) ∨ Interleaves b a (words k)) := by
  exact Prove2MeLambieHansonUhrikStrongGuessing.stationary_fibers_proof

