/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Minimum limiting density has decay exponent at least one half

This is the statement a reader audits. It is `Prove2MeErdosHammerConvexDensities.extremal_density` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/erdos-hammer-838/extremal-density.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeErdosHammerConvexDensities.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeErdosHammerConvexDensities/extremal_density.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeErdosHammerConvexDensities: copied, `import` lines removed ----
section

namespace Prove2MeErdosHammerConvexDensities

abbrev Word (d : ℕ) := Fin d → Bool

def LexLt {d : ℕ} (a b : Word d) : Prop :=
  ∃ i : Fin d, a i=false ∧ b i=true ∧ ∀ j, j < i → a j=b j

def Up {d : ℕ} (a b c : Word d) : Prop :=
  ∃ i : Fin d, a i=false ∧ b i=false ∧ c i=true ∧
    ∀ j, j < i → a j=b j ∧ b j=c j

def OrderedTurn {d : ℕ} (a b c : Word d) : Prop :=
  LexLt a b ∧ LexLt b c ∧ Up a b c

def ReversedTurn {d : ℕ} (a b c : Word d) : Prop :=
  LexLt a b ∧ LexLt b c ∧ ¬ Up a b c

def PositiveTurn {d : ℕ} (a b c : Word d) : Prop :=
  OrderedTurn a b c ∨ OrderedTurn b c a ∨ OrderedTurn c a b ∨
  ReversedTurn a c b ∨ ReversedTurn c b a ∨ ReversedTurn b a c

def StrictlyInside {d : ℕ} (x a b c : Word d) : Prop :=
  (PositiveTurn a b x ↔ PositiveTurn a b c) ∧
  (PositiveTurn b c x ↔ PositiveTurn a b c) ∧
  (PositiveTurn c a x ↔ PositiveTurn a b c)

def BinaryConvex {d k : ℕ} (w : Fin k ↪ Word d) : Prop :=
  ∀ i a b c : Fin k, i ≠ a → i ≠ b → i ≠ c → a ≠ b → a ≠ c → b ≠ c →
    ¬ StrictlyInside (w i) (w a) (w b) (w c)

noncomputable def binaryFraction (k d : ℕ) : ℝ :=
  (Set.ncard {w : Fin k ↪ Word d | BinaryConvex w} : ℝ)/((2^d).descFactorial k : ℝ)

noncomputable def cupProb : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k+2 => (k+2 : ℝ)/((2 : ℝ)^(k+2)-2)*cupProb (k+1)

noncomputable def convexProb (k : ℕ) : ℝ :=
  if k < 2 then 1 else
    (∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ)*cupProb j*cupProb (k-j))/((2 : ℝ)^k-2)

noncomputable def log2 (x : ℝ) : ℝ := Real.log x/Real.log 2

abbrev Plane := ℝ × ℝ

def cross (a b c : Plane) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def GeneralPosition {n : ℕ} (p : Fin n → Plane) : Prop :=
  Function.Injective p ∧ ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → cross (p a) (p b) (p c) ≠ 0

def ConvexVertices {n : ℕ} (p : Fin n → Plane) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, p a ∉ convexHull ℝ (p '' {b | b ∈ S ∧ b ≠ a})

noncomputable def extremal (k n : ℕ) : ℝ :=
  sInf {v | ∃ p : Fin n → Plane, GeneralPosition p ∧
    v=(Set.ncard {S : Finset (Fin n) | S.card=k ∧ ConvexVertices p S} : ℝ)/(n.choose k : ℝ)}

noncomputable def limitingDensity (k : ℕ) : ℝ :=
  sSup {v | ∃ n : ℕ, k ≤ n ∧ v=extremal k n}

end Prove2MeErdosHammerConvexDensities

end

open Prove2MeErdosHammerConvexDensities

open scoped BigOperators

theorem Prove2MeErdosHammerConvexDensities.extremal_density :
    (∀ k : ℕ, 3 ≤ k → Filter.Tendsto (extremal k) Filter.atTop (nhds (limitingDensity k))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      limitingDensity k ≤ (2 : ℝ)^(-((1/2-ε)*(k : ℝ)^2)) := by
  sorry

