/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# The asymmetric two-gap bound for the Hayashi–Yoshida estimator

This is the statement a reader audits. It is `Prove2MeTwoGapVariance.rayleigh` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/djellout-yang-hayashi-yoshida-ldp/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeTwoGapVariance.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeTwoGapVariance/rayleigh.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeTwoGapVariance: copied, `import` lines removed ----
section

open scoped Classical
open Filter Topology

namespace Prove2MeTwoGapVariance

abbrev Coords := Fin 3 → ℝ × ℝ

def normSq (x : Coords) : ℝ := ∑ i, ((x i).1^2 + (x i).2^2)

noncomputable def form (ρ b t : ℝ) (x : Coords) : ℝ :=
  let s : Fin 3 → ℝ := ![1, Real.sqrt b, Real.sqrt t]
  let u := fun i => s i * (x i).1
  let v := fun i => s i * (ρ * (x i).1 + Real.sqrt (1-ρ^2) * (x i).2)
  (u 0 + u 1) * (v 0 + v 1 + v 2) + u 2 * (v 1 + v 2)

end Prove2MeTwoGapVariance

end

open scoped Classical
open Filter Topology

open Prove2MeTwoGapVariance

theorem Prove2MeTwoGapVariance.rayleigh (ρ b t : ℝ) (hl : -1 < ρ) (hr : ρ < 1)
    (hb : 0 < b) (ht : 0 < t) :
    ∃ x : Coords, normSq x = 1 ∧
      ((1+ρ) + t + ρ/(1+ρ)*t^2) / (1 + t/(2*(1+ρ))) ≤ 2 * form ρ b t x := by
  sorry

