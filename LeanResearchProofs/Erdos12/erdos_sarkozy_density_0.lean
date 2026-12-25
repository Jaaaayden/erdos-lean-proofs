/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos12.Defs

/-! Proof of `Erdos12.erdos_12.variants.erdos_sarkozy_density_0`, as written by the harness's prover (helper lemmas verbatim). -/

public section

open Filter Set
namespace Erdos12

section
theorem erdos12_pair (A : Set ℕ)
    (h : ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A), a ∣ b + c → a < b → a < c → b = c)
    (U V n0 X : ℕ) (hU : 1 ≤ U) (hn0 : 1 ≤ n0) (hXd : X = V + U * n0) (hX : X ∈ A)
    [NeZero X] (j s : ZMod X) (hjs : j + s = 2 * (n0 : ZMod X))
    (m m' : ℕ) (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (hY : V + U * j.val + U * X * m ∈ A) (hZ : V + U * s.val + U * X * m' ∈ A) :
    j = s ∧ m = m' := by
  have hU1 : 1 * n0 ≤ U * n0 := Nat.mul_le_mul hU le_rfl
  have hX1 : 1 ≤ X := by omega
  have hjv : ((j.val : ℕ) : ZMod X) = j := by
    first | exact ZMod.natCast_zmod_val j | simp
  have hsv : ((s.val : ℕ) : ZMod X) = s := by
    first | exact ZMod.natCast_zmod_val s | simp
  have hdiv : X ∣ (V + U * j.val + U * X * m) + (V + U * s.val + U * X * m') := by
    rw [← CharP.cast_eq_zero_iff (ZMod X) X]
    have hX0 : ((V + U * n0 : ℕ) : ZMod X) = 0 := by
      rw [← hXd]; exact ZMod.natCast_self X
    simp only [Nat.cast_add, Nat.cast_mul, hjv, hsv, ZMod.natCast_self, mul_zero, zero_mul,
      add_zero] at hX0 ⊢
    linear_combination 2 * hX0 + (U : ZMod X) * hjs
  have h2 : 1 * X * 2 ≤ U * X * m := Nat.mul_le_mul (Nat.mul_le_mul hU le_rfl) hm
  have h3 : 1 * X * 2 ≤ U * X * m' := Nat.mul_le_mul (Nat.mul_le_mul hU le_rfl) hm'
  have hXY : X < V + U * j.val + U * X * m := by omega
  have hXZ : X < V + U * s.val + U * X * m' := by omega
  have hYZ := h X hX _ hY _ hZ hdiv hXY hXZ
  have e1 : U * (j.val + X * m) = U * (s.val + X * m') := by
    have q1 : U * (j.val + X * m) = U * j.val + U * X * m := by ring
    have q2 : U * (s.val + X * m') = U * s.val + U * X * m' := by ring
    omega
  have e2 : j.val + X * m = s.val + X * m' := Nat.eq_of_mul_eq_mul_left (by omega) e1
  have e3 : (j.val + X * m) % X = (s.val + X * m') % X := by rw [e2]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt j),
    Nat.mod_eq_of_lt (ZMod.val_lt s)] at e3
  have hjs' : j = s := ZMod.val_injective X e3
  refine ⟨hjs', ?_⟩
  rw [e3] at e2
  have e4 : X * m = X * m' := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) e4

theorem erdos12_small (P : ℕ → Prop) [DecidablePred P] (N : ℕ)
    (hP : ∀ m m', 2 ≤ m → 2 ≤ m' → P m → P m' → m = m') :
    ((Finset.range N).filter P).card ≤ 3 := by
  have h1 : (Finset.range N).filter P ⊆
      Finset.range 2 ∪ ((Finset.range N).filter P).filter (fun m => 2 ≤ m) := by
    intro x hx
    rw [Finset.mem_union]
    by_cases hx2 : 2 ≤ x
    · exact Or.inr (Finset.mem_filter.2 ⟨hx, hx2⟩)
    · exact Or.inl (Finset.mem_range.2 (by omega))
  have h2 : (((Finset.range N).filter P).filter (fun m => 2 ≤ m)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter, Finset.mem_filter] at ha hb
    exact hP a b ha.2 hb.2 ha.1.2 hb.1.2
  calc ((Finset.range N).filter P).card
      ≤ (Finset.range 2 ∪ ((Finset.range N).filter P).filter (fun m => 2 ≤ m)).card :=
        Finset.card_le_card h1
    _ ≤ (Finset.range 2).card + (((Finset.range N).filter P).filter (fun m => 2 ≤ m)).card :=
        Finset.card_union_le _ _
    _ ≤ 3 := by rw [Finset.card_range]; omega

theorem erdos12_split (A : Set ℕ) [DecidablePred (· ∈ A)] (U V X N : ℕ) [NeZero X] :
    ((Finset.range (X * N)).filter (fun n => V + U * n ∈ A)).card ≤
      ∑ j : ZMod X, ((Finset.range N).filter (fun m => V + U * j.val + U * X * m ∈ A)).card := by
  calc ((Finset.range (X * N)).filter (fun n => V + U * n ∈ A)).card
      ≤ (Finset.univ.biUnion (fun j : ZMod X =>
          ((Finset.range N).filter (fun m => V + U * j.val + U * X * m ∈ A)).image
            (fun m => j.val + X * m))).card := by
        apply Finset.card_le_card
        intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        rw [Finset.mem_biUnion]
        refine ⟨(n : ZMod X), Finset.mem_univ _, ?_⟩
        rw [Finset.mem_image]
        have hd := Nat.mod_add_div n X
        have hv : (n : ZMod X).val = n % X := by
          first | exact ZMod.val_natCast n | simp
        refine ⟨n / X, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range, hv]
          refine ⟨Nat.div_lt_of_lt_mul hn.1, ?_⟩
          have e : V + U * (n % X) + U * X * (n / X) = V + U * n := by
            calc V + U * (n % X) + U * X * (n / X) = V + U * (n % X + X * (n / X)) := by ring
              _ = V + U * n := by rw [hd]
          rw [e]; exact hn.2
        · rw [hv]; exact hd
    _ ≤ ∑ j : ZMod X, (((Finset.range N).filter
          (fun m => V + U * j.val + U * X * m ∈ A)).image (fun m => j.val + X * m)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j : ZMod X, ((Finset.range N).filter (fun m => V + U * j.val + U * X * m ∈ A)).card :=
        Finset.sum_le_sum (fun j _ => Finset.card_image_le)

set_option maxHeartbeats 800000 in
theorem erdos12_claim (A : Set ℕ) [DecidablePred (· ∈ A)]
    (h : ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A), a ∣ b + c → a < b → a < c → b = c) (k : ℕ) :
    ∀ U V : ℕ, 1 ≤ U → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (((Finset.range N).filter (fun n => V + U * n ∈ A)).card : ℝ) ≤ (1 / 2 ^ k + ε) * N := by
  induction k with
  | zero =>
    intro U V hU ε hε
    refine ⟨0, fun N _ => ?_⟩
    have h1 : ((Finset.range N).filter (fun n => V + U * n ∈ A)).card ≤ N := by
      calc _ ≤ (Finset.range N).card := Finset.card_filter_le _ _
        _ = N := Finset.card_range N
    have h2 : (((Finset.range N).filter (fun n => V + U * n ∈ A)).card : ℝ) ≤ N := by
      exact_mod_cast h1
    have h3 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have h4 : (1:ℝ) / 2 ^ 0 = 1 := by norm_num
    rw [h4]
    nlinarith
  | succ k ih =>
    intro U V hU ε hε
    have h2k : (1:ℝ) ≤ 2 ^ k := by
      first
        | exact one_le_pow₀ (by norm_num)
        | exact one_le_pow_of_one_le' (by norm_num) k
        | (exact_mod_cast Nat.one_le_two_pow)
    have hq0 : (0:ℝ) ≤ 1 / 2 ^ k := by positivity
    have hq1 : (1:ℝ) / 2 ^ k ≤ 1 := by
      rw [div_le_iff₀ (show (0:ℝ) < 2 ^ k by positivity)]; linarith
    have hq2 : (1:ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by
      rw [pow_succ, div_div]
    by_cases hex : ∃ n0, 1 ≤ n0 ∧ V + U * n0 ∈ A
    · obtain ⟨n0, hn0, hXA'⟩ := hex
      obtain ⟨X, hXd⟩ : ∃ X, X = V + U * n0 := ⟨_, rfl⟩
      have hXA : X ∈ A := by rw [hXd]; exact hXA'
      have hU1 : 1 * n0 ≤ U * n0 := Nat.mul_le_mul hU le_rfl
      have hX1 : 1 ≤ X := by omega
      haveI : NeZero X := ⟨by omega⟩
      have hUX : 1 ≤ U * X := by have := Nat.mul_le_mul hU hX1; omega
      have hsub : ∀ j : ZMod X, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
          (((Finset.range N).filter (fun n => V + U * j.val + U * X * n ∈ A)).card : ℝ)
            ≤ (1 / 2 ^ k + ε) * N :=
        fun j => ih (U * X) (V + U * j.val) hUX ε hε
      choose N0f hN0f using hsub
      obtain ⟨c, hc⟩ : ∃ c : ℕ → ZMod X → ℝ, c = fun N j =>
          (((Finset.range N).filter (fun m => V + U * j.val + U * X * m ∈ A)).card : ℝ) :=
        ⟨_, rfl⟩
      have hpair : ∀ N : ℕ, Finset.univ.sup N0f ≤ N → ∀ j : ZMod X,
          c N j + c N (2 * (n0 : ZMod X) - j) ≤ (1 / 2 ^ k + ε) * N + 6 := by
        intro N hN j
        have hB : ∀ i : ZMod X, c N i ≤ (1 / 2 ^ k + ε) * N := by
          intro i
          rw [hc]
          exact hN0f i N (le_trans (Finset.le_sup (f := N0f) (Finset.mem_univ i)) hN)
        have hBpos : (0:ℝ) ≤ (1 / 2 ^ k + ε) * N := mul_nonneg (by linarith) (Nat.cast_nonneg N)
        have hsum : j + (2 * (n0 : ZMod X) - j) = 2 * (n0 : ZMod X) := by ring
        by_cases hjj : j = 2 * (n0 : ZMod X) - j
        · have hjj2 : j + j = 2 * (n0 : ZMod X) := by linear_combination hjj
          have hs3 := erdos12_small (fun m => V + U * j.val + U * X * m ∈ A) N
            (fun m m' hm hm' hY hZ =>
              (erdos12_pair A h U V n0 X hU hn0 hXd hXA j j hjj2 m m' hm hm' hY hZ).2)
          have h7 : c N j ≤ 3 := by simp only [hc]; exact_mod_cast hs3
          rw [← hjj]
          linarith
        · by_cases hex2 : ∃ m, 2 ≤ m ∧ V + U * j.val + U * X * m ∈ A
          · obtain ⟨m, hm, hYm⟩ := hex2
            have hs3 := erdos12_small
              (fun m => V + U * (2 * (n0 : ZMod X) - j).val + U * X * m ∈ A) N
              (fun m1 m2 hm1 hm2 hY1 hY2 =>
                absurd (erdos12_pair A h U V n0 X hU hn0 hXd hXA j _ hsum m m1 hm hm1 hYm hY1).1
                  hjj)
            have h7 : c N (2 * (n0 : ZMod X) - j) ≤ 3 := by simp only [hc]; exact_mod_cast hs3
            have h8 := hB j
            linarith
          · push_neg at hex2
            have hs3 := erdos12_small (fun m => V + U * j.val + U * X * m ∈ A) N
              (fun m1 m2 hm1 hm2 hY1 hY2 => absurd hY1 (hex2 m1 hm1))
            have h7 : c N j ≤ 3 := by simp only [hc]; exact_mod_cast hs3
            have h8 := hB (2 * (n0 : ZMod X) - j)
            linarith
      have hperm : ∀ N : ℕ, ∑ j : ZMod X, c N (2 * (n0 : ZMod X) - j) = ∑ j : ZMod X, c N j := by
        intro N
        first
          | exact Fintype.sum_bijective (fun j => 2 * (n0 : ZMod X) - j)
              (Function.Involutive.bijective (by intro j; simp)) _ _ (fun j => rfl)
          | exact Equiv.sum_comp (Equiv.subLeft (2 * (n0 : ZMod X))) (c N)
      refine ⟨X * Finset.univ.sup N0f + ⌈(8 + ε) * X / ε⌉₊, fun M hM => ?_⟩
      obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = M / X + 1 := ⟨_, rfl⟩
      have hdm := Nat.div_add_mod M X
      have hXN : M ≤ X * N := by
        have h2 := Nat.mod_lt M (show 0 < X by omega)
        rw [hNdef, mul_add, mul_one]; omega
      have hXN2 : X * N ≤ M + X := by
        rw [hNdef, mul_add, mul_one]; omega
      have hNN1 : Finset.univ.sup N0f ≤ N := by
        have h1 : Finset.univ.sup N0f * X ≤ M := by
          rw [mul_comm]; omega
        have h2 : Finset.univ.sup N0f ≤ M / X := (Nat.le_div_iff_mul_le (by omega)).2 h1
        omega
      have hc1 : ((Finset.range M).filter (fun n => V + U * n ∈ A)).card ≤
          ((Finset.range (X * N)).filter (fun n => V + U * n ∈ A)).card := by
        apply Finset.card_le_card
        intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn ⊢
        exact ⟨by omega, hn.2⟩
      have hc3 : (((Finset.range M).filter (fun n => V + U * n ∈ A)).card : ℝ) ≤
          ∑ j : ZMod X, c N j := by
        have := le_trans hc1 (erdos12_split A U V X N)
        simp only [hc]
        exact_mod_cast this
      have hS : 2 * ∑ j : ZMod X, c N j ≤ X * ((1 / 2 ^ k + ε) * N + 6) := by
        have h1 : ∑ j : ZMod X, (c N j + c N (2 * (n0 : ZMod X) - j)) ≤
            ∑ j : ZMod X, ((1 / 2 ^ k + ε) * (N:ℝ) + 6) :=
          Finset.sum_le_sum (fun j _ => hpair N hNN1 j)
        have h2 : ∑ j : ZMod X, (c N j + c N (2 * (n0 : ZMod X) - j)) =
            ∑ j : ZMod X, c N j + ∑ j : ZMod X, c N (2 * (n0 : ZMod X) - j) :=
          Finset.sum_add_distrib
        have h3 : ∑ j : ZMod X, ((1 / 2 ^ k + ε) * (N:ℝ) + 6) =
            X * ((1 / 2 ^ k + ε) * N + 6) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        rw [h2, h3, hperm N] at h1
        linarith
      have hXNr : (X:ℝ) * N ≤ M + X := by exact_mod_cast hXN2
      have hMr : (8 + ε) * X / ε ≤ (M:ℝ) := by
        have h1 : ((8 + ε) * X / ε) ≤ (⌈(8 + ε) * (X:ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈(8 + ε) * (X:ℝ) / ε⌉₊ : ℝ) ≤ M := by
          exact_mod_cast le_trans (Nat.le_add_left _ _) hM
        linarith
      have hMr2 : (8 + ε) * X ≤ M * ε := (div_le_iff₀ hε).1 hMr
      have h5 : (1 / 2 ^ k + ε) * ((X:ℝ) * N) ≤ (1 / 2 ^ k + ε) * (M + X) :=
        mul_le_mul_of_nonneg_left hXNr (by linarith)
      have h6 : (1 / 2 ^ k) * (X:ℝ) ≤ 1 * X := mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg X)
      have hX0 : (0:ℝ) ≤ X := Nat.cast_nonneg X
      rw [hq2]
      linarith
    · push_neg at hex
      refine ⟨⌈1 / ε⌉₊, fun N hN => ?_⟩
      have h1 : ((Finset.range N).filter (fun n => V + U * n ∈ A)).card ≤ 1 := by
        calc ((Finset.range N).filter (fun n => V + U * n ∈ A)).card
            ≤ (Finset.range 1).card := by
              apply Finset.card_le_card
              intro n hn
              rw [Finset.mem_filter] at hn
              rw [Finset.mem_range]
              by_contra hcon
              exact hex n (by omega) hn.2
          _ = 1 := Finset.card_range 1
      have h2 : (((Finset.range N).filter (fun n => V + U * n ∈ A)).card : ℝ) ≤ 1 := by
        exact_mod_cast h1
      have hN' : (1 / ε : ℝ) ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
      have h3 : 1 ≤ N * ε := (div_le_iff₀ hε).1 hN'
      have h4 : (0:ℝ) ≤ 1 / 2 ^ (k + 1) * N := by positivity
      linarith
end

/--
Erdős and Sárközy proved that such an $A$ must have density 0.
[ErSa70] Erd\H os, P. and Sárk\"ozi, A., On the divisibility properties of sequences of integers.
    Proc. London Math. Soc. (3) (1970), 97-101
-/
theorem erdos_12.variants.erdos_sarkozy_density_0_proof (A : Set ℕ) (hA : IsGood A) : A.HasDensity 0 := by
  classical
  have hmain : Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ A)).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1/2:ℝ) < 1)
    obtain ⟨N0, hN0⟩ := erdos12_claim A hA.2 k 1 0 le_rfl (ε/2) (half_pos hε)
    refine ⟨max N0 1, fun N hN => ?_⟩
    show dist ((((Finset.range N).filter (fun n => n ∈ A)).card : ℝ) / N) 0 < ε
    have hN1 : N0 ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0:ℝ) < N := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast this
    have hb := hN0 N hN1
    have e : (Finset.range N).filter (fun n => 0 + 1 * n ∈ A) =
        (Finset.range N).filter (fun n => n ∈ A) := by
      ext n; simp
    rw [e] at hb
    rw [one_div_pow] at hk
    have hk2 := mul_lt_mul_of_pos_right hk hNpos
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), div_lt_iff₀ hNpos]
    linarith
  have hconv : ∀ N : ℕ, (((Finset.range N).filter (fun n => n ∈ A)).card : ℝ) / N =
      A.partialDensity Set.univ N := by
    intro N
    unfold Set.partialDensity
    congr 1
    · congr 1
      first
        | (rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [Set.interIio]; done)
        | (rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [Set.interIio]; tauto)
        | (rw [← Set.ncard_coe_finset]; congr 1; ext x; simp; done)
        | (rw [← Set.ncard_coe_finset]; congr 1; ext x; simp; tauto)
    · congr 1
      have hr : ((Finset.range N : Finset ℕ) : Set ℕ).ncard = N := by
        rw [Set.ncard_coe_finset, Finset.card_range]
      refine Eq.trans hr.symm ?_
      congr 1
      ext x
      first
        | (simp [Set.interIio]; done)
        | (simp; done)
  exact hmain.congr hconv

end Erdos12
