/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeLambieHansonUhrikStrongGuessing` Challenge files: the same text as in them. -/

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
