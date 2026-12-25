/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Natural density of the two dominant primes

This is the statement a reader audits. It is `Prove2MeDivisorSumPreimages.dominant_family_density` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/erdos-granville-pomerance-spiro/dominant-family-density.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeDivisorSumPreimages.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeDivisorSumPreimages/dominant_family_density.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeDivisorSumPreimages: copied, `import` lines removed ----
section

namespace Prove2MeDivisorSumPreimages

def aliquot (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d)-n

def Density (A : Set ℕ) (a : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (Set.ncard (A ∩ Set.Icc 1 N) : ℝ)/(N : ℝ))
    Filter.atTop (nhds a)

def TwoLargest (n p q l : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ q ≤ p ∧ 1 ≤ l ∧ n=p*q*l ∧
    ∀ r : ℕ, r.Prime → r ∣ l → r ≤ q

def Dominant (n : ℕ) : Prop :=
  ∃ p q l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ l ∧ n=p*q*l ∧ q*l < p ∧ l < q

def BelowRootPower (n : ℕ) : Prop :=
  ∃ p q l : ℕ, TwoLargest n p q l ∧ p^2 ≤ n ∧ n^6 ≤ (p*q)^7

def SmallCofactor (n : ℕ) : Prop :=
  ∃ p q l : ℕ, TwoLargest n p q l ∧ p^2 ≤ n ∧
    let u := Real.log l/Real.log n
    let v := Real.log q/Real.log n
    0 ≤ u ∧ 1/2-u ≤ v ∧ v ≤ (1-u)/2 ∧ 5*u+3*v ≤ 2 ∧ 9*u+v ≤ 2

def ThirdPrimeGeneral (n : ℕ) : Prop :=
  ∃ p q r w : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ r < q ∧ q < p ∧
    1 ≤ w ∧ n=p*q*r*w ∧ n < p^2 ∧ w^3 < r

def ThirdPrime (n : ℕ) : Prop :=
  ∃ p q r w : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ r < q ∧ q < p ∧
    1 ≤ w ∧ n=p*q*r*w ∧ n < p^2 ∧ w^3 < r ∧ q ≤ r*w

end Prove2MeDivisorSumPreimages

end

open Prove2MeDivisorSumPreimages

open scoped BigOperators

theorem Prove2MeDivisorSumPreimages.dominant_family_density :
    Density {n | Dominant n} ((Real.log 2)^2) := by
  sorry

