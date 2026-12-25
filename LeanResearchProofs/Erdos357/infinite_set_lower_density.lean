/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos357.Defs

/-! Proof of `Erdos357.erdos_357.variants.infinite_set_lower_density`, as written by the harness's prover (helper lemmas verbatim). -/

public section

namespace Erdos357
open Filter Asymptotics

section
theorem erdos357_aux_div (p q b n : ℕ) (ε : ℝ) (hε : 0 < ε) (h : ε < (p:ℝ) / q)
    (hp : p ≤ n) (hb : b ≤ q) : ε * b < n := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    rw [Nat.cast_zero, div_zero] at h
    linarith
  · have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [lt_div_iff₀ hq'] at h
    have h1 : (b:ℝ) ≤ q := by exact_mod_cast hb
    have h2 : (p:ℝ) ≤ n := by exact_mod_cast hp
    nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]

theorem erdos357_hcount_aux (A : ℕ → ℕ) (hA : StrictMono A) (M j : ℕ)
    (hj : j < (Set.range A ∩ Set.Iio M).ncard) : A j < M := by
  by_contra h
  push_neg at h
  have hsub : Set.range A ∩ Set.Iio M ⊆ A '' Set.Iio j := by
    rintro y ⟨⟨k, rfl⟩, hk⟩
    have hk' : A k < M := hk
    refine ⟨k, ?_, rfl⟩
    show k < j
    by_contra hkj
    push_neg at hkj
    have := hA.monotone hkj
    omega
  have h1 := Set.ncard_le_ncard hsub ((Set.finite_Iio j).image A)
  have h2 := Set.ncard_image_le (f := A) (Set.finite_Iio j)
  have h3 : (Set.Iio j).ncard = j := by
    first
      | rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
      | simp
  omega

theorem erdos357_liminf_aux (g : ℕ → ℝ) (h0 : ∀ b, 0 ≤ g b)
    (hfr : ∀ ε : ℝ, 0 < ε → ∃ᶠ b in Filter.atTop, g b ≤ ε) :
    Filter.liminf g Filter.atTop = 0 := by
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop g := by
    first
      | exact Filter.isBoundedUnder_of ⟨0, fun b => h0 b⟩
      | exact ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun b => h0 b))⟩
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop g := by
    refine ⟨1, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨x, hx1, hx2⟩ := (ha.and_frequently (hfr 1 one_pos)).exists
    exact le_trans hx1 hx2
  apply le_antisymm
  · by_contra hcon
    push_neg at hcon
    have := Filter.liminf_le_of_frequently_le (hfr _ (half_pos hcon)) hbdd
    linarith
  · exact Filter.le_liminf_of_le hcob (Filter.Eventually.of_forall h0)

theorem erdos357_core_aux (A : ℕ → ℕ) (hA : HasDistinctSums A) (ε : ℝ) (hε : 0 < ε) (N0 : ℕ)
    (hN : ∀ b ≥ N0, ∀ j : ℕ, (j : ℝ) < ε * b → A j < b) : False := by
  have hA' : Set.InjOn (fun J : Finset ℕ => ∑ x ∈ J, A x)
      {J : Finset ℕ | (J : Set ℕ).OrdConnected} := hA
  have htend : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1)))
      Filter.atTop Filter.atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨T, hT⟩ := (htend.eventually_ge_atTop (2 / ε)).exists
  have hT' : 2 / ε ≤ ∑ i ∈ Finset.range T, (1 / ((i:ℝ) + 1)) := hT
  rw [div_le_iff₀ hε] at hT'
  obtain ⟨K, hK⟩ := exists_nat_gt ((T:ℝ) * (ε + 1 + (T:ℝ)))
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = N0 * T + K := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ, ∀ l, d l = ⌊ε * ((X / (l + 1) : ℕ) : ℝ)⌋₊ - l :=
    ⟨fun l => ⌊ε * ((X / (l + 1) : ℕ) : ℝ)⌋₊ - l, fun l => rfl⟩
  have hl : ∀ l, l < T → (ε * (X:ℝ) * (1 / ((l:ℝ) + 1)) - (ε + 1 + (T:ℝ)) ≤ (d l : ℝ)) ∧
      (∀ i, i < d l → ∀ x ∈ Finset.Ico i (i + (l + 1)), A x < X / (l + 1)) := by
    intro l hlT
    obtain ⟨M, hM⟩ : ∃ M, M = X / (l + 1) := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = ⌊ε * (M:ℝ)⌋₊ := ⟨_, rfl⟩
    have hdl : d l = F - l := by rw [hd, hF, hM]
    rw [← hM, hdl]
    have hn1 : M * (l + 1) ≤ X := by rw [hM]; exact Nat.div_mul_le_self X (l + 1)
    have hdm := Nat.div_add_mod X (l + 1)
    rw [← hM] at hdm
    have hmod : X % (l + 1) < l + 1 := Nat.mod_lt X (by omega)
    obtain ⟨r, hr⟩ : ∃ r, r = X % (l + 1) := ⟨_, rfl⟩
    rw [← hr] at hdm hmod
    have hN0X : N0 * (l + 1) ≤ X := by
      rw [hX]
      exact le_trans (Nat.mul_le_mul (le_refl N0) (by omega : l + 1 ≤ T)) (Nat.le_add_right _ _)
    have hL : (0:ℝ) < (l:ℝ) + 1 := by positivity
    have r1 : (M:ℝ) * ((l:ℝ) + 1) ≤ X := by exact_mod_cast hn1
    have r2 : ((l:ℝ) + 1) * M + r = X := by exact_mod_cast hdm
    have r3 : (r:ℝ) < l + 1 := by exact_mod_cast hmod
    have r4 : (N0:ℝ) * ((l:ℝ) + 1) ≤ X := by exact_mod_cast hN0X
    have hXlt : (X:ℝ) < ((l:ℝ) + 1) * (M + 1) := by nlinarith
    have hN0M : N0 ≤ M := by
      have h5 : (N0:ℝ) < M + 1 := by
        by_contra hcon
        push_neg at hcon
        have := mul_le_mul_of_nonneg_right hcon hL.le
        nlinarith
      have h6 : N0 < M + 1 := by exact_mod_cast h5
      omega
    have hFle : (F:ℝ) ≤ ε * M := by
      rw [hF]; exact Nat.floor_le (mul_nonneg hε.le (Nat.cast_nonneg _))
    have hFgt : ε * (M:ℝ) < F + 1 := by rw [hF]; exact Nat.lt_floor_add_one _
    constructor
    · obtain ⟨e, he⟩ : ∃ e, e = F - l := ⟨_, rfl⟩
      rw [← he]
      have hnat : F ≤ e + l := by omega
      have hnat' : (F:ℝ) ≤ e + l := by exact_mod_cast hnat
      have hXL : (X:ℝ) / ((l:ℝ) + 1) < M + 1 := by rw [div_lt_iff₀ hL]; linarith
      have e1 : ε * (X:ℝ) * (1 / ((l:ℝ) + 1)) = ε * ((X:ℝ) / ((l:ℝ) + 1)) := by ring
      have e2 : ε * ((X:ℝ) / ((l:ℝ) + 1)) ≤ ε * (M + 1) :=
        mul_le_mul_of_nonneg_left hXL.le hε.le
      have hlT' : (l:ℝ) ≤ T := by exact_mod_cast hlT.le
      rw [e1]
      nlinarith
    · intro i hi x hx
      rw [Finset.mem_Ico] at hx
      have hxF : x < F := by omega
      have hxr : (x:ℝ) < ε * M := by
        have h1 : (x:ℝ) < F := by exact_mod_cast hxF
        linarith
      exact hN M hN0M x hxr
  have hcard : ((Finset.range T).sigma (fun l => Finset.range (d l))).card
      ≤ (Finset.range X).card := by
    apply Finset.card_le_card_of_injOn
      (fun p : (_ : ℕ) × ℕ => ∑ x ∈ Finset.Ico p.2 (p.2 + (p.1 + 1)), A x)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
      simp only [Finset.mem_coe, Finset.mem_range]
      obtain ⟨_, hval⟩ := hl p.1 hp.1
      have hlt := hval p.2 hp.2
      calc ∑ x ∈ Finset.Ico p.2 (p.2 + (p.1 + 1)), A x
          < ∑ x ∈ Finset.Ico p.2 (p.2 + (p.1 + 1)), X / (p.1 + 1) :=
            Finset.sum_lt_sum_of_nonempty ⟨p.2, Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩⟩ hlt
        _ = (p.1 + 1) * (X / (p.1 + 1)) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
            congr 1
            omega
        _ ≤ X := by rw [mul_comm]; exact Nat.div_mul_le_self X (p.1 + 1)
    · rintro ⟨l, i⟩ _ ⟨l', i'⟩ _ hpq
      have hmem : ∀ a b : ℕ, (Finset.Ico a b) ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
        intro a b
        show ((Finset.Ico a b : Finset ℕ) : Set ℕ).OrdConnected
        rw [Finset.coe_Ico]
        exact Set.ordConnected_Ico
      have hJ : Finset.Ico i (i + (l + 1)) = Finset.Ico i' (i' + (l' + 1)) :=
        hA' (hmem i (i + (l + 1))) (hmem i' (i' + (l' + 1))) hpq
      have hc := congrArg Finset.card hJ
      rw [Nat.card_Ico, Nat.card_Ico] at hc
      have h1 : i ∈ Finset.Ico i' (i' + (l' + 1)) := by
        rw [← hJ]; exact Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩
      have h2 : i' ∈ Finset.Ico i (i + (l + 1)) := by
        rw [hJ]; exact Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩
      rw [Finset.mem_Ico] at h1 h2
      obtain rfl : l = l' := by omega
      obtain rfl : i = i' := by omega
      rfl
  simp only [Finset.card_sigma, Finset.card_range] at hcard
  have hcardR : (∑ l ∈ Finset.range T, (d l : ℝ)) ≤ (X : ℝ) := by exact_mod_cast hcard
  have hsum : ∑ l ∈ Finset.range T, (ε * (X:ℝ) * (1 / ((l:ℝ) + 1)) - (ε + 1 + (T:ℝ)))
      ≤ ∑ l ∈ Finset.range T, (d l : ℝ) :=
    Finset.sum_le_sum (fun l hlm => (hl l (Finset.mem_range.mp hlm)).1)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hKX : K ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hKXR : (K:ℝ) ≤ X := by exact_mod_cast hKX
  have hXnn : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have h2X := mul_le_mul_of_nonneg_left hT' hXnn
  nlinarith
end

/-- Suppose $A$ is an infinite set such that all finite sums of consecutive terms of $A$ are distinct.
Then $A$ has lower density 0. -/
theorem erdos_357.variants.infinite_set_lower_density_proof (A : ℕ → ℕ) (hA : StrictMono A)
    (hA : HasDistinctSums A) : (Set.range A).lowerDensity = 0 := by
  have hmono : StrictMono A := by assumption
  have hIio : ∀ b : ℕ, (Set.Iio b).ncard = b := fun b => by
    first
      | rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
      | simp
  first | unfold Set.lowerDensity | delta Set.lowerDensity | simp only [Set.lowerDensity]
  apply erdos357_liminf_aux
  · intro b
    try dsimp only
    first
      | positivity
      | (unfold Set.partialDensity; positivity)
      | (simp only [Set.partialDensity]; positivity)
  · intro ε hε
    by_contra hcon
    rw [Filter.not_frequently] at hcon
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hcon
    refine erdos357_core_aux A hA ε hε N0 (fun b hb j hj => ?_)
    have hlt := not_le.mp (hN0 b hb)
    try dsimp only at hlt
    try unfold Set.partialDensity at hlt
    have hfin : (Set.range A ∩ Set.Iio b).Finite := (Set.finite_Iio b).subset (fun x hx => hx.2)
    have key : ε * (b:ℝ) < ((Set.range A ∩ Set.Iio b).ncard : ℝ) := by
      refine erdos357_aux_div _ _ b _ ε hε hlt ?_ ?_
      · first
          | exact le_refl _
          | (refine Set.ncard_le_ncard ?_ hfin; intro x hx; exact ⟨hx.1.1, hx.2⟩)
          | (refine Set.ncard_le_ncard ?_ hfin; intro x hx; exact ⟨hx.1, hx.2⟩)
          | (refine Set.ncard_le_ncard ?_ hfin; intro x hx; simp_all [Set.interIio])
          | (refine Set.ncard_le_ncard ?_ hfin; intro x hx; simp_all)
          | (rw [← Set.ncard_coe_finset]; refine Set.ncard_le_ncard ?_ hfin; intro x hx; simp_all)
      · first
          | exact le_refl _
          | (refine le_trans (hIio b).symm.le (Set.ncard_le_ncard ?_ ((Set.finite_Iio b).subset ?_)) <;>
              intro x hx <;>
              first
                | exact hx.2
                | exact ⟨Set.mem_univ x, hx⟩
                | exact ⟨trivial, hx⟩
                | simp_all [Set.interIio]
                | simp_all)
    exact erdos357_hcount_aux A hmono b j (by exact_mod_cast hj.trans key)

end Erdos357
