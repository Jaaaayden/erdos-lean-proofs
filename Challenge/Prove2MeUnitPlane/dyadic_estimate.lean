/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# A fixed Gaussian interaction approximates the planar unit count

This is the statement a reader audits. It is `Prove2MeUnitPlane.dyadic_estimate` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/erdos-unit-dyadic/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeUnitPlane.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeUnitPlane/dyadic_estimate.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeUnitPlane: copied, `import` lines removed ----
section

open Filter MeasureTheory

noncomputable section

namespace Prove2MeUnitPlane

abbrev Point := Fin 2 → ℝ
abbrev Config (n : ℕ) := Fin n → Point

def sq (p q : Point) : ℝ := (p 0 - q 0)^2 + (p 1 - q 1)^2

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2

def contacts {n : ℕ} (x : Config n) : Finset (Fin n × Fin n) := by
  classical
  exact (pairs n).filter fun e => sq (x e.1) (x e.2) = 1

def optimum (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ x : Config n, Function.Injective x ∧ (contacts x).card = k}

def kernel (t r : ℝ) : ℝ :=
  if r = 0 then 0 else Real.exp (-1 / r) / (t + (r - 1)^2)

def gaussian (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x : Config n, (∏ i : Fin n, Real.exp (-sq (x i) 0 / 2) / (2 * Real.pi)) *
    ∏ e ∈ pairs n, kernel t (sq (x e.1) (x e.2))

def HasExponent (n : ℕ) (g : ℝ) : Prop :=
  Tendsto (fun t : ℝ => Real.log (gaussian n t) / Real.log (1 / t))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds g)

def dyadic (n : ℕ) : ℝ :=
  limsup (fun j : ℕ => Real.log (gaussian n ((1 / 2 : ℝ)^j)) / (Real.log 2 * j)) atTop

end Prove2MeUnitPlane

end

open Filter Prove2MeUnitPlane

theorem Prove2MeUnitPlane.dyadic_estimate :
    (∀ n : ℕ, 2 ≤ n →
      (optimum n : ℝ) - n + 3/2 ≤ dyadic n ∧ dyadic n ≤ (optimum n : ℝ)) ∧
    Tendsto (fun n : ℕ => (optimum n : ℝ) / dyadic n) atTop (nhds 1) := by
  sorry

