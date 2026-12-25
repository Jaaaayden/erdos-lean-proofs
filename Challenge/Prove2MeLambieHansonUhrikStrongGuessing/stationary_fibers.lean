/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# A single ladder system works for every bounded-parameter sequence and coloring

This is the statement a reader audits. It is `Prove2MeLambieHansonUhrikStrongGuessing.stationary_fibers` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/lambie-hanson-uhrik-disjoint-type-guessing/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeLambieHansonUhrikStrongGuessing.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeLambieHansonUhrikStrongGuessing/stationary_fibers.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeLambieHansonUhrikStrongGuessing: copied, `import` lines removed ----
section

namespace Prove2MeLambieHansonUhrikStrongGuessing

abbrev O := {a : Ordinal.{0} | a < Ordinal.omega 1}

def Limit (a : O) : Prop :=
  (∃ b : O, b < a) ∧ ∀ b : O, b < a → ∃ c : O, b < c ∧ c < a

def Club (S : Set O) : Prop :=
  (∀ a : O, ∃ b ∈ S, a < b) ∧
  ∀ a : O, Limit a → (∀ b : O, b < a → ∃ c ∈ S, b < c ∧ c < a) → a ∈ S

def Stationary (S : Set O) : Prop :=
  ∀ E : Set O, Club E → (S ∩ E).Nonempty

def LadderSystem (C : O → ℕ → O) : Prop :=
  ∀ a : O, Limit a → StrictMono (C a) ∧ (∀ n, C a n < a) ∧
    ∀ b : O, b < a → ∃ n, b ≤ C a n

def ValidTypes (width : ℕ → ℕ) (words : ℕ → List Bool) : Prop :=
  ∀ k, 1 ≤ width k ∧ (words k).count false=width k ∧
    (words k).count true=width k ∧ (words k).getLast?=some true

def beforeLastZero (w : List Bool) : List Bool := (w.reverse.dropWhile id).drop 1

def depth (w : List Bool) : ℕ := (beforeLastZero w).count true

def lowerReach (w : List Bool) : ℕ :=
  (((beforeLastZero w).dropWhile (fun b => !b)).drop 1).count false

def BoundedTypes (words : ℕ → List Bool) : Prop :=
  ∃ d r : ℕ, ∀ k, depth (words k) ≤ d ∧ lowerReach (words k) ≤ r

def Interleaves {n : ℕ} (a b : Fin n → O) (w : List Bool) : Prop :=
  StrictMono a ∧ StrictMono b ∧ Disjoint (Set.range a) (Set.range b) ∧
  ∃ z : Fin (2*n) → O, StrictMono z ∧ Set.range z=Set.range a ∪ Set.range b ∧
    ∀ i : Fin (2*n), (z i ∈ Set.range a ↔ w[i.val]?=some false) ∧
      (z i ∈ Set.range b ↔ w[i.val]?=some true)

end Prove2MeLambieHansonUhrikStrongGuessing

end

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
  sorry

