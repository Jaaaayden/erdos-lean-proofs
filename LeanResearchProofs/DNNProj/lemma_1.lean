/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formalpedia (Apache-2.0).
-/
module

public import LeanResearchProofs.DNNProj.Defs

/-!
Proof of `DNNProj.lemma_1`, as the harness's prover wrote it; the final theorem is renamed
`lemma_1_proof`.
-/

public section

open scoped RealInnerProductSpace

namespace DNNProj

variable {X W Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

section
theorem lemma_1_aux (D : Set W) (h : W → ℝ) (hc : ConvexOn ℝ D h)
    (hd : DifferentiableOn ℝ h (interior D)) (hs : StrictConvexOn ℝ (interior D) h)
    (w0 w1 : W) (h0 : w0 ∈ interior D) (h1 : w1 ∈ D)
    (hle : h w1 ≤ h w0 + ⟪gradient h w0, w1 - w0⟫) : w1 = w0 := by
  by_contra hne
  set d := w1 - w0 with hd_def
  have hdne : d ≠ 0 := sub_ne_zero.mpr hne
  set G := ⟪gradient h w0, d⟫
  set φ : ℝ → ℝ := fun t => h (w0 + t • d)
  set S : Set ℝ := {t | w0 + t • d ∈ interior D}
  have hS : StrictConvexOn ℝ S φ := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      have := hs.1 hx hy ha hb hab
      show w0 + (a • x + b • y) • d ∈ interior D
      convert this using 1
      rw [add_smul, smul_add, smul_add, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
      have : w0 = a • w0 + b • w0 := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [this]
      abel
    · intro x hx y hy hxy a b ha hb hab
      have hne' : w0 + x • d ≠ w0 + y • d := by
        intro e
        apply hxy
        have e2 : (x - y) • d = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel e)
        rcases smul_eq_zero.mp e2 with h | h
        · linarith
        · exact absurd h hdne
      have := hs.2 hx hy hne' ha hb hab
      simp only [φ]
      convert this using 2
      rw [add_smul, smul_add, smul_add, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
      have : w0 = a • w0 + b • w0 := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [this]
      abel
  have hderiv : HasDerivAt φ G 0 := by
    have hda : DifferentiableAt ℝ h w0 :=
      (hd w0 h0).differentiableAt (isOpen_interior.mem_nhds h0)
    have hf := hda.hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => w0 + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add w0
    have := hf.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
    have eq : fderiv ℝ h w0 d = G := by
      show _ = ⟪gradient h w0, d⟫
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [eq] at this
    exact this
  obtain ⟨δ, hδ0, hδ1, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ∈ S := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w0 h0
    have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hdne
    refine ⟨min 1 (ε / (2 * ‖d‖)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_min one_pos (by positivity))]
    have h2 : min 1 (ε / (2 * ‖d‖)) * ‖d‖ ≤ ε / (2 * ‖d‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hdn.le
    have h3 : ε / (2 * ‖d‖) * ‖d‖ = ε / 2 := by field_simp
    linarith
  have h0S : (0:ℝ) ∈ S := by simpa [S] using h0
  have key := hS.lt_slope_of_hasDerivAt h0S hδS hδ0 hderiv
  have hconv : φ δ ≤ (1 - δ) * h w0 + δ * h w1 := by
    have := hc.2 (interior_subset h0) h1 (by linarith : (0:ℝ) ≤ 1 - δ) hδ0.le (by ring)
    have e : w0 + δ • d = (1 - δ) • w0 + δ • w1 := by
      rw [hd_def, smul_sub, sub_smul, one_smul]; abel
    simp only [φ, e]
    simpa [smul_eq_mul] using this
  rw [slope_def_field] at key
  have : φ 0 = h w0 := by simp [φ]
  rw [this, lt_div_iff₀ (by linarith)] at key
  nlinarith

theorem lemma_1_main (P : LinConvexProblem X W Y) (hP : P.Standing) (x0 : X) (y0 : Y)
    (hK : P.KKT x0 y0) : ∀ x ∈ P.solP, P.F x = P.F x0 := by
  obtain ⟨_, hp, hH, _⟩ := hP
  obtain ⟨hint, ⟨v, hv, hsum⟩, hmem, hN⟩ := hK
  intro x hx
  have hth := hx.2 x0 hmem
  have hNx := hN _ hx.1
  have hdom0 : P.F x0 ∈ P.domh := interior_subset hint
  obtain ⟨hv1, hv2, hv3⟩ := hv
  set p0 := (P.p x0).toReal with hp0
  have ep0 : P.p x0 = (p0 : EReal) := (EReal.coe_toReal hv1 hv2).symm
  have hth0 : P.theta x0 = ((P.h (P.F x0) + ⟪P.c, x0⟫ + p0 : ℝ) : EReal) := by
    simp only [LinConvexProblem.theta, LinConvexProblem.hExt, hdom0, if_true, ep0]
    norm_cast
  rw [hth0] at hth
  have hFx : P.F x ∈ P.domh := by
    by_contra hc
    have : P.theta x = ⊤ := by
      simp only [LinConvexProblem.theta, LinConvexProblem.hExt, hc, if_false]
      rw [EReal.top_add_coe, EReal.top_add_of_ne_bot (hp.1 x)]
    rw [this] at hth
    exact EReal.coe_ne_top _ (top_le_iff.mp hth)
  have hpx : P.p x ≠ ⊤ := by
    intro hc
    have : P.theta x = ⊤ := by
      simp only [LinConvexProblem.theta, LinConvexProblem.hExt, hFx, if_true, hc]
      exact EReal.add_top_of_ne_bot (by norm_cast; exact EReal.coe_ne_bot _)
    rw [this] at hth
    exact EReal.coe_ne_top _ (top_le_iff.mp hth)
  set p1 := (P.p x).toReal with hp1
  have ep1 : P.p x = (p1 : EReal) := (EReal.coe_toReal hpx (hp.1 x)).symm
  have hthx : P.theta x = ((P.h (P.F x) + ⟪P.c, x⟫ + p1 : ℝ) : EReal) := by
    simp only [LinConvexProblem.theta, LinConvexProblem.hExt, hFx, if_true, ep1]
    norm_cast
  rw [hthx] at hth
  have hreal : P.h (P.F x) + ⟪P.c, x⟫ + p1 ≤ P.h (P.F x0) + ⟪P.c, x0⟫ + p0 := by
    exact_mod_cast hth
  have hsub := hv3 x
  rw [ep1] at hsub
  have hsub' : p0 + ⟪v, x - x0⟫ ≤ p1 := by exact_mod_cast hsub
  have hveq : v = -(LinearMap.adjoint P.F (gradient P.h (P.F x0)) + P.c
      + LinearMap.adjoint P.A y0) := by
    rw [eq_neg_iff_add_eq_zero, ← hsum]; abel
  have e1 : ⟪v, x - x0⟫ = -⟪gradient P.h (P.F x0), P.F x - P.F x0⟫ - ⟪P.c, x - x0⟫
      - ⟪y0, P.A x - P.b - (P.A x0 - P.b)⟫ := by
    rw [hveq, inner_neg_left, inner_add_left, inner_add_left, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_left, map_sub, map_sub]
    have : P.A x - P.b - (P.A x0 - P.b) = P.A x - P.A x0 := by abel
    rw [this]; ring
  have e2 : ⟪P.c, x - x0⟫ = ⟪P.c, x⟫ - ⟪P.c, x0⟫ := inner_sub_right _ _ _
  refine lemma_1_aux P.domh P.h hH.1 hH.2.1 hH.2.2 (P.F x0) (P.F x) hint hFx ?_
  linarith
end

/-- **Lemma 1** (Cui–Liang–Sun–Toh, arXiv:2009.11272v2, p.8). Under the standing assumptions of
§3.1, the value `ℱx` is invariant over `x ∈ SOL_P`: for any `x′, x″ ∈ SOL_P`, `ℱx′ = ℱx″`. -/
theorem lemma_1_proof (P : LinConvexProblem X W Y) (hP : P.Standing) :
    ∀ x₁ ∈ P.solP, ∀ x₂ ∈ P.solP, P.F x₁ = P.F x₂ := by
  obtain ⟨x0, y0, hK⟩ := hP.2.2.2
  intro x₁ h₁ x₂ h₂
  rw [lemma_1_main P hP x0 y0 hK x₁ h₁, lemma_1_main P hP x0 y0 hK x₂ h₂]

end DNNProj
