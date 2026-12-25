/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos856.Defs

/-! Proof of `Erdos856.erdos_856.variants.erdos_upper`, as written by the harness's prover (helper lemmas verbatim). -/

public section

open Filter Asymptotics
namespace Erdos856

section
lemma lcm_eq_of_mul_prime {a b p q L : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : a * p = L) (hb : b * q = L) : Nat.lcm a b = L := by
  have hqa : q ∣ a := by
    have h1 : q ∣ a * p := ⟨b, by rw [ha, ← hb, Nat.mul_comm]⟩
    rcases (Nat.Prime.dvd_mul hq).mp h1 with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm hpq
  obtain ⟨c, rfl⟩ := hqa
  have hb' : b = c * p := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [Nat.mul_comm q b, hb, ← ha, Nat.mul_assoc]
  subst hb'
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr (Ne.symm hpq)
  have key : Nat.lcm (q * c) (c * p) = q * p * c := by
    rw [Nat.mul_comm c p]
    first
    | (rw [Nat.lcm_mul_right, Nat.Coprime.lcm_eq_mul hcop])
    | (rcases Nat.eq_zero_or_pos c with hc | hc
       · subst hc; simp
       · have h1 := Nat.gcd_mul_lcm (q * c) (p * c)
         rw [Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one hcop, Nat.one_mul] at h1
         apply Nat.eq_of_mul_eq_mul_left hc
         rw [h1]; ring)
  rw [key, ← ha]; ring

lemma prime_of_mem_pb {n p : ℕ} (h : p ∈ Nat.primesBelow n) : p.Prime ∧ p < n := by
  first
  | exact ⟨(Nat.mem_primesBelow.mp h).2, (Nat.mem_primesBelow.mp h).1⟩
  | (simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at h; exact ⟨h.2, h.1⟩)

lemma fiber_card_lt (k N : ℕ) (A P : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hP : ∀ p ∈ P, p.Prime) (hfree : ¬ HasEqualLcmTuple k A) (L : ℕ) :
    ((A ×ˢ P).filter (fun x : ℕ × ℕ => x.1 * x.2 = L)).card < k := by
  obtain ⟨F, hF⟩ : ∃ F, F = (A ×ˢ P).filter (fun x : ℕ × ℕ => x.1 * x.2 = L) := ⟨_, rfl⟩
  rw [← hF]
  have hmemF : ∀ x ∈ F, (x.1 ∈ A ∧ x.2 ∈ P) ∧ x.1 * x.2 = L := by
    intro x hx
    rw [hF, Finset.mem_filter, Finset.mem_product] at hx
    exact hx
  by_contra hcon
  push_neg at hcon
  apply hfree
  have hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx' := hmemF x (Finset.mem_coe.mp hx)
    have hy' := hmemF y (Finset.mem_coe.mp hy)
    have ha := Finset.mem_Icc.mp (hA hx'.1.1)
    have h1 : x.1 * x.2 = x.1 * y.2 := by
      rw [hx'.2]; rw [hxy]; exact hy'.2.symm
    exact Prod.ext hxy (Nat.eq_of_mul_eq_mul_left (by omega) h1)
  have hcardS : (F.image Prod.fst).card = F.card := Finset.card_image_of_injOn hinj
  obtain ⟨S, hS, hScard⟩ : ∃ S ⊆ F.image Prod.fst, S.card = k := by
    first
    | exact Finset.exists_subset_card_eq (by omega)
    | exact Finset.exists_smaller_set _ _ (by omega)
  refine ⟨S, ?_, hScard, L, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hS ha)
    exact (hmemF x hx).1.1
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hS ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hS hb)
    have hx' := hmemF x hx
    have hy' := hmemF y hy
    have hpx := hP _ hx'.1.2
    have hpy := hP _ hy'.1.2
    have hne : x.2 ≠ y.2 := by
      intro h
      apply hab
      apply Nat.eq_of_mul_eq_mul_right hpx.pos
      rw [hx'.2, h, hy'.2]
    exact lcm_eq_of_mul_prime hpx hpy hne hx'.2 hy'.2

lemma key_bound (k N : ℕ) (hk : 1 ≤ k) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hfree : ¬ HasEqualLcmTuple k A) :
    (∑ a ∈ A, (a:ℝ)⁻¹) * (∑ p ∈ Nat.primesBelow (N+1), (p:ℝ)⁻¹)
      ≤ ((k:ℝ) - 1) * ∑ L ∈ Finset.Icc 1 (N*N), (L:ℝ)⁻¹ := by
  have hPmem : ∀ p ∈ Nat.primesBelow (N+1), p.Prime ∧ p < N + 1 :=
    fun p hp => prime_of_mem_pb hp
  have h1 : (∑ a ∈ A, (a:ℝ)⁻¹) * (∑ p ∈ Nat.primesBelow (N+1), (p:ℝ)⁻¹)
      = ∑ x ∈ A ×ˢ Nat.primesBelow (N+1), (((x.1 * x.2 : ℕ)) : ℝ)⁻¹ := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    show (a:ℝ)⁻¹ * (p:ℝ)⁻¹ = (((a * p : ℕ)) : ℝ)⁻¹
    rw [Nat.cast_mul, mul_inv]
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hcard : ∀ L : ℕ, ((((A ×ˢ Nat.primesBelow (N+1)).filter
      (fun x : ℕ × ℕ => x.1 * x.2 = L)).card : ℕ) : ℝ) ≤ (k:ℝ) - 1 := by
    intro L
    have h := fiber_card_lt k N A (Nat.primesBelow (N+1)) hA (fun p hp => (hPmem p hp).1) hfree L
    have h2 : ((A ×ˢ Nat.primesBelow (N+1)).filter
        (fun x : ℕ × ℕ => x.1 * x.2 = L)).card + 1 ≤ k := by omega
    have h3 : ((((A ×ˢ Nat.primesBelow (N+1)).filter
        (fun x : ℕ × ℕ => x.1 * x.2 = L)).card : ℕ) : ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast h2
    linarith
  rw [h1]
  calc ∑ x ∈ A ×ˢ Nat.primesBelow (N+1), (((x.1 * x.2 : ℕ)) : ℝ)⁻¹
      = ∑ L ∈ (A ×ˢ Nat.primesBelow (N+1)).image (fun x : ℕ × ℕ => x.1 * x.2),
          ((A ×ˢ Nat.primesBelow (N+1)).filter (fun x : ℕ × ℕ => x.1 * x.2 = L)).card
            • (L:ℝ)⁻¹ :=
        Finset.sum_comp (fun L : ℕ => (L:ℝ)⁻¹) (fun x : ℕ × ℕ => x.1 * x.2)
    _ ≤ ∑ L ∈ (A ×ˢ Nat.primesBelow (N+1)).image (fun x : ℕ × ℕ => x.1 * x.2),
          ((k:ℝ) - 1) * (L:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro L _
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard L) (by positivity)
    _ ≤ ∑ L ∈ Finset.Icc 1 (N*N), ((k:ℝ) - 1) * (L:ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro L hL
          obtain ⟨⟨a, p⟩, hx, rfl⟩ := Finset.mem_image.mp hL
          have ha : a ∈ A := (Finset.mem_product.mp hx).1
          have hp : p ∈ Nat.primesBelow (N+1) := (Finset.mem_product.mp hx).2
          have ha' := Finset.mem_Icc.mp (hA ha)
          have hp' := hPmem p hp
          have hp2 := hp'.1.two_le
          show a * p ∈ Finset.Icc 1 (N*N)
          rw [Finset.mem_Icc]
          exact ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_le_mul ha'.2 (by omega)⟩
        · intro L _ _
          exact mul_nonneg (by linarith) (by positivity)
    _ = ((k:ℝ) - 1) * ∑ L ∈ Finset.Icc 1 (N*N), (L:ℝ)⁻¹ := by rw [Finset.mul_sum]

lemma harmonic_cast_eq (n : ℕ) :
    ((harmonic n : ℚ) : ℝ) = ∑ i ∈ Finset.Icc 1 n, (i:ℝ)⁻¹ := by
  first
  | (rw [harmonic_eq_sum_Icc, Rat.cast_sum]
     exact Finset.sum_congr rfl (fun i _ => by simp))
  | simp [harmonic_eq_sum_Icc]

lemma loglog_le (N : ℕ) (hN : 3 ≤ N) :
    Real.log (Real.log N) ≤ 2 * ∑ p ∈ Nat.primesBelow (N+1), (p:ℝ)⁻¹ := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH : Real.log N ≤ ∑ n ∈ Finset.Icc 1 N, (n:ℝ)⁻¹ := by
    have h1 : Real.log ((N:ℝ) + 1) ≤ ((harmonic N : ℚ) : ℝ) := by
      exact_mod_cast log_add_one_le_harmonic N
    have h2 := harmonic_cast_eq N
    have h3 : Real.log N ≤ Real.log ((N:ℝ) + 1) := Real.log_le_log hNpos (by linarith)
    linarith
  have hgeom : ∀ p : ℕ, p.Prime → (0:ℝ) ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1/2 := by
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h0 : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
    have hm : (p:ℝ)⁻¹ * p = 1 := inv_mul_cancel₀ (by linarith : (0:ℝ) < p).ne'
    refine ⟨h0, by nlinarith⟩
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖((p ^ n : ℕ) : ℝ)⁻¹‖) := by
    intro p hp
    obtain ⟨h0, h1⟩ := hgeom p hp
    refine (summable_geometric_of_lt_one h0 (by linarith)).congr (fun n => ?_)
    first
    | (simp; done)
    | (rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; push_cast; rw [inv_pow])
  have hmain := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun m : ℕ => ((m:ℝ))⁻¹) (by simp)
    (fun _ => by simp only [Nat.cast_mul, mul_inv]) hsum (N+1)).2
  have hind : HasSum ((Nat.smoothNumbers (N+1)).indicator (fun m : ℕ => ((m:ℝ))⁻¹))
      (∏ p ∈ Nat.primesBelow (N+1), ∑' n : ℕ, ((p ^ n : ℕ) : ℝ)⁻¹) := by
    rw [← hasSum_subtype_iff_indicator]
    exact hmain
  have hle := sum_le_hasSum (Finset.Icc 1 N)
    (fun i _ => Set.indicator_nonneg (fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m)) i) hind
  have hsumeq : ∑ i ∈ Finset.Icc 1 N,
      (Nat.smoothNumbers (N+1)).indicator (fun m : ℕ => ((m:ℝ))⁻¹) i
        = ∑ n ∈ Finset.Icc 1 N, (n:ℝ)⁻¹ := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_Icc.mp hi
    have hmem : i ∈ Nat.smoothNumbers (N+1) := by
      first
      | exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
      | exact Nat.mem_smoothNumbers.mpr ⟨by omega, fun p hp => by
          have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hp); omega⟩
    rw [Set.indicator_of_mem hmem]
  have hprod : ∏ p ∈ Nat.primesBelow (N+1), ∑' n : ℕ, ((p ^ n : ℕ) : ℝ)⁻¹
      = ∏ p ∈ Nat.primesBelow (N+1), (1 - (p:ℝ)⁻¹)⁻¹ := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    obtain ⟨h0, h1⟩ := hgeom p (prime_of_mem_pb hp).1
    rw [← tsum_geometric_of_lt_one h0 (by linarith)]
    exact tsum_congr (fun n => by simp)
  have hE : ∑ n ∈ Finset.Icc 1 N, (n:ℝ)⁻¹ ≤ ∏ p ∈ Nat.primesBelow (N+1), (1 - (p:ℝ)⁻¹)⁻¹ :=
    hsumeq.symm.le.trans (hle.trans hprod.le)
  have hX : ∏ p ∈ Nat.primesBelow (N+1), (1 - (p:ℝ)⁻¹)⁻¹
      ≤ Real.exp (2 * ∑ p ∈ Nat.primesBelow (N+1), (p:ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p hp
      obtain ⟨h0, h1⟩ := hgeom p (prime_of_mem_pb hp).1
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      obtain ⟨h0, h1⟩ := hgeom p (prime_of_mem_pb hp).1
      have hpos : 0 < 1 - (p:ℝ)⁻¹ := by linarith
      have hA : (1 - (p:ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p:ℝ)⁻¹ := by
        have hy : (1 - (p:ℝ)⁻¹)⁻¹ * (1 - (p:ℝ)⁻¹) = 1 := inv_mul_cancel₀ hpos.ne'
        have hy0 : 0 ≤ (1 - (p:ℝ)⁻¹)⁻¹ := inv_nonneg.mpr hpos.le
        nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1/2 - (p:ℝ)⁻¹)]
      have hB := Real.add_one_le_exp (2 * (p:ℝ)⁻¹)
      linarith
  have hlogpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h4 : Real.log N ≤ Real.exp (2 * ∑ p ∈ Nat.primesBelow (N+1), (p:ℝ)⁻¹) := by linarith
  have h5 := Real.log_le_log hlogpos h4
  rwa [Real.log_exp] at h5
end

/--
Erdős [Er70, p. 127] notes that
$$f_k(N) \ll \frac{\log N}{\log\log N}.$$

The implied constant depends on $k$.
-/
theorem erdos_856.variants.erdos_upper_proof (k : ℕ) (hk : 3 ≤ k) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, f k N ≤ C * (Real.log N / Real.log (Real.log N)) := by
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨6 * k, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with N hN
  have hNr : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hlogN : 1 < Real.log N := by
    have h1 : Real.exp 1 < N := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hm : 0 < Real.log (Real.log N) := Real.log_pos hlogN
  have hP := loglog_le N (by omega)
  have hT : ∑ L ∈ Finset.Icc 1 (N*N), (L:ℝ)⁻¹ ≤ 1 + 2 * Real.log N := by
    have h1 : ((harmonic (N*N) : ℚ) : ℝ) ≤ 1 + Real.log ((N:ℝ) * N) := by
      exact_mod_cast harmonic_le_one_add_log (N*N)
    have h2 := harmonic_cast_eq (N*N)
    have h3 : Real.log ((N:ℝ) * N) = Real.log N + Real.log N :=
      Real.log_mul hNpos.ne' hNpos.ne'
    linarith
  unfold f
  refine csSup_le ?_ ?_
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, by simp⟩
    rintro ⟨S, hS, hcard, _⟩
    rw [Finset.subset_empty] at hS
    subst hS
    rw [Finset.card_empty] at hcard
    omega
  · rintro s ⟨A, hA, hfree, rfl⟩
    have hmainA := key_bound k N (by omega) A hA hfree
    have hSA : 0 ≤ ∑ a ∈ A, (a:ℝ)⁻¹ := Finset.sum_nonneg (fun a _ => by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hm]
    have e1 := mul_le_mul_of_nonneg_left hP hSA
    have e2 := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ (k:ℝ) - 1)
    have e3 : (k:ℝ) * 1 ≤ (k:ℝ) * Real.log N :=
      mul_le_mul_of_nonneg_left hlogN.le (by positivity)
    have hl0 : 0 ≤ Real.log N := by linarith
    linarith

end Erdos856
