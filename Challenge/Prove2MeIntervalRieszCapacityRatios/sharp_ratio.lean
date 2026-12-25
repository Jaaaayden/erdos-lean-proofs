/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# The full one-dimensional range and both equality cases

This is the statement a reader audits. It is `Prove2MeIntervalRieszCapacityRatios.sharp_ratio` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/fan-interval-riesz-capacity/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeIntervalRieszCapacityRatios.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeIntervalRieszCapacityRatios/sharp_ratio.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeIntervalRieszCapacityRatios: copied, `import` lines removed ----
section

namespace Prove2MeIntervalRieszCapacityRatios

def SupportedLaw (K : Set ℝ) (μ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ μ Kᶜ = 0

noncomputable def powerMoment (r : ℝ) (μ : MeasureTheory.Measure ℝ) : ENNReal :=
  ∫⁻ p : ℝ × ℝ, if p.1 = p.2 ∧ r < 0 then ⊤
    else ENNReal.ofReal (|p.1 - p.2|^r) ∂(μ.prod μ)

noncomputable def logarithmicMean (μ : MeasureTheory.Measure ℝ) : ℝ :=
  let positive := ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.log |p.1 - p.2|) ∂(μ.prod μ)
  let negative := ∫⁻ p : ℝ × ℝ, if p.1 = p.2 then ⊤
    else ENNReal.ofReal (-Real.log |p.1 - p.2|) ∂(μ.prod μ)
  if negative = ⊤ then 0 else Real.exp (positive.toReal - negative.toReal)

noncomputable def powerMean (r : ℝ) (μ : MeasureTheory.Measure ℝ) : ℝ :=
  if r = 0 then logarithmicMean μ
  else if powerMoment r μ = ⊤ then 0 else (powerMoment r μ).toReal^(r⁻¹)

noncomputable def capacity (r : ℝ) (K : Set ℝ) : ℝ :=
  sSup {v : ℝ | ∃ μ, SupportedLaw K μ ∧ v = powerMean r μ}

noncomputable def innerCapacity (r : ℝ) (K : Set ℝ) : ℝ :=
  sSup {v : ℝ | ∃ J : Set ℝ, IsCompact J ∧ J ⊆ K ∧ v = capacity r J}

noncomputable def unitRatio (r s : ℝ) : ℝ :=
  capacity r (Set.Icc 0 1) / capacity s (Set.Icc 0 1)

end Prove2MeIntervalRieszCapacityRatios

end

open Prove2MeIntervalRieszCapacityRatios

open scoped BigOperators

theorem Prove2MeIntervalRieszCapacityRatios.sharp_ratio (K : Set ℝ) (hK : IsCompact K) (r s : ℝ)
    (hr : -1 < r) (hrs : r < s) (hs : s < 1) (hcap : 0 < capacity s K) :
    capacity r K / capacity s K ≤ unitRatio r s ∧
    (capacity r K / capacity s K = unitRatio r s ↔
      if 0 < s then ∃ a b : ℝ, a < b ∧ K = Set.Icc a b
      else ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ K ∧
        innerCapacity s (K \ Set.Icc a b) = 0) := by
  sorry

