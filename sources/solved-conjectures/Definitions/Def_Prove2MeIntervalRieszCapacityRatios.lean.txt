import Mathlib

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
