/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeMulticolorSteinerSails.Defs

/-!
Proof of `Prove2MeMulticolorSteinerSails.linear_threshold`, as the harness's prover wrote it; the final theorem is renamed
`Prove2MeMulticolorSteinerSails.linear_threshold_proof`.
-/

public section

open Prove2MeMulticolorSteinerSails

open scoped BigOperators

section
lemma lt_del {n : ℕ} (F : System n) (h3 : ∀ B ∈ F, B.card = 3) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), (F.filter (· ⊆ S)).card = k →
    ∃ I ⊆ S, (∀ B ∈ F, ¬ B ⊆ I) ∧ S.card ≤ I.card + k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hS
    by_cases h : ∃ B ∈ F, B ⊆ S
    · obtain ⟨B, hB, hBS⟩ := h
      have hne : B.Nonempty := by
        rw [← Finset.card_pos, h3 B hB]; norm_num
      obtain ⟨x, hx⟩ := hne
      have hsub : F.filter (· ⊆ S.erase x) ⊂ F.filter (· ⊆ S) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨B, by simp [hB, hBS], ?_⟩
          simp only [Finset.mem_filter, not_and]
          intro _ h'
          exact Finset.notMem_erase x S (h' hx)
        · intro D hD
          simp only [Finset.mem_filter] at hD ⊢
          exact ⟨hD.1, hD.2.trans (Finset.erase_subset _ _)⟩
      have hlt := Finset.card_lt_card hsub
      obtain ⟨I, hI, hI2, hI3⟩ := ih _ (hS ▸ hlt) (S.erase x) rfl
      refine ⟨I, hI.trans (Finset.erase_subset _ _), hI2, ?_⟩
      have := Finset.card_erase_add_one (hBS hx)
      omega
    · push_neg at h
      exact ⟨S, le_refl _, h, by omega⟩

lemma lt_avg {n : ℕ} (F : System n) (h3 : ∀ B ∈ F, B.card = 3) (W : Finset (Fin n))
    (s : ℕ) (hs : s ≤ W.card) :
    ∃ S ⊆ W, S.card = s ∧
      (F.filter (· ⊆ S)).card * (W.card.choose 3) ≤ (F.filter (· ⊆ W)).card * s.choose 3 := by
  classical
  by_cases hs3 : s < 3
  · obtain ⟨S, hSW, hSc⟩ := Finset.exists_subset_card_eq hs
    refine ⟨S, hSW, hSc, ?_⟩
    have : F.filter (· ⊆ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B hB hBS
      have := Finset.card_le_card hBS
      rw [h3 B hB] at this; omega
    rw [this]; simp
  push_neg at hs3
  set P := Finset.powersetCard s W with hP
  have hPne : P.Nonempty := Finset.powersetCard_nonempty.mpr hs
  obtain ⟨S, hSP, hSmin⟩ := Finset.exists_min_image P (fun S => (F.filter (· ⊆ S)).card) hPne
  rw [hP, Finset.mem_powersetCard] at hSP
  refine ⟨S, hSP.1, hSP.2, ?_⟩
  set g := (F.filter (· ⊆ S)).card with hg
  set f := (F.filter (· ⊆ W)).card with hf
  have hsum : P.card • g ≤ ∑ T ∈ P, (F.filter (· ⊆ T)).card :=
    Finset.card_nsmul_le_sum _ _ _ hSmin
  have hfib : ∀ B ∈ F, (P.filter (fun T => B ⊆ T)).card ≤
      if B ⊆ W then (W.card - 3).choose (s - 3) else 0 := by
    intro B hB
    split_ifs with hBW
    · apply le_of_eq
      rw [← h3 B hB, ← Finset.card_sdiff_of_subset hBW, ← Finset.card_powersetCard]
      apply Finset.card_nbij' (fun T => T \ B) (fun T => T ∪ B)
      · intro T hT
        simp only [Finset.coe_filter, Finset.mem_coe, hP, Finset.mem_powersetCard,
          Set.mem_setOf_eq] at hT ⊢
        refine ⟨Finset.sdiff_subset_sdiff hT.1.1 (le_refl _), ?_⟩
        rw [Finset.card_sdiff_of_subset hT.2, hT.1.2]
      · intro T hT
        simp only [Finset.coe_filter, Finset.mem_coe, hP, Finset.mem_powersetCard,
          Set.mem_setOf_eq] at hT ⊢
        have hdis : Disjoint T B := by
          rw [Finset.subset_sdiff] at hT; exact hT.1.2
        refine ⟨⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hBW, ?_⟩,
          Finset.subset_union_right⟩
        have hBc := h3 B hB
        rw [Finset.card_union_of_disjoint hdis, hT.2]; omega
      · intro T hT
        simp only [Finset.coe_filter, Finset.mem_coe, hP, Finset.mem_powersetCard,
          Set.mem_setOf_eq] at hT
        exact Finset.sdiff_union_of_subset hT.2
      · intro T hT
        simp only [Finset.coe_filter, Finset.mem_coe, hP, Finset.mem_powersetCard,
          Set.mem_setOf_eq] at hT
        have hdis : Disjoint T B := by
          rw [Finset.subset_sdiff] at hT; exact hT.1.2
        exact Finset.union_sdiff_cancel_right hdis
    · apply le_of_eq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T hT hBT
      rw [hP, Finset.mem_powersetCard] at hT
      exact hBW (hBT.trans hT.1)
  have hcount : ∑ T ∈ P, (F.filter (· ⊆ T)).card ≤ f * (W.card - 3).choose (s - 3) := by
    have e1 : ∑ T ∈ P, (F.filter (· ⊆ T)).card = ∑ B ∈ F, (P.filter (fun T => B ⊆ T)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [e1]
    refine le_trans (Finset.sum_le_sum hfib) ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcard : P.card = W.card.choose s := Finset.card_powersetCard _ _
  rw [hcard, smul_eq_mul] at hsum
  have hcm := Nat.choose_mul (n := W.card) (k := s) (s := 3) hs3
  have hpos : 0 < W.card.choose s := Nat.choose_pos hs
  have h1 : W.card.choose s * g ≤ f * (W.card - 3).choose (s - 3) := le_trans hsum hcount
  have h2 : W.card.choose s * (g * W.card.choose 3) ≤ W.card.choose s * (f * s.choose 3) := by
    calc W.card.choose s * (g * W.card.choose 3) = (W.card.choose s * g) * W.card.choose 3 := by
          ring
      _ ≤ (f * (W.card - 3).choose (s - 3)) * W.card.choose 3 := Nat.mul_le_mul_right _ h1
      _ = f * (W.card.choose 3 * (W.card - 3).choose (s - 3)) := by ring
      _ = f * (W.card.choose s * s.choose 3) := by rw [hcm]
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h2 hpos

lemma lt_key {n : ℕ} (F : System n) (h3 : ∀ B ∈ F, B.card = 3) (W : Finset (Fin n))
    (Δ a : ℕ) (hdeg : ∀ p ∈ W, (F.filter (fun B => B ⊆ W ∧ p ∈ B)).card ≤ Δ)
    (hind : ∀ S ⊆ W, (∀ B ∈ F, ¬ B ⊆ S) → S.card ≤ a) :
    W.card ^ 2 ≤ (Δ + 1) * (3 * a + 2) ^ 2 := by
  classical
  set w := W.card with hw
  set r := Nat.sqrt (Δ + 1) with hr
  set m := r + 1 with hm
  have hm2 : Δ + 1 < m * m := Nat.lt_succ_sqrt (Δ + 1)
  have hr2 : r ^ 2 ≤ Δ + 1 := Nat.sqrt_le' (Δ + 1)
  have hr1 : 1 ≤ r := by
    rw [hr, Nat.le_sqrt]; omega
  set s := w / m with hs
  have hms : m * s ≤ w := by rw [mul_comm]; exact Nat.div_mul_le_self w m
  have hwlt : w < m * (s + 1) := by
    rw [hs]
    have := Nat.lt_div_mul_add (a := w) (b := m) (by omega)
    rw [mul_comm] at this; linarith
  have hsw : s ≤ w := Nat.div_le_self w m
  obtain ⟨S, hSW, hSc, hSb⟩ := lt_avg F h3 W s hsw
  obtain ⟨I, hIS, hIind, hIc⟩ := lt_del F h3 _ S rfl
  have hIa := hind I (hIS.trans hSW) hIind
  set b := (F.filter (· ⊆ S)).card with hb
  set f := (F.filter (· ⊆ W)).card with hf
  have h3b : 3 * b ≤ s := by
    by_cases hs3 : s < 3
    · have : b = 0 := by
        rw [hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hB hBS
        have := Finset.card_le_card hBS
        rw [h3 B hB] at this; omega
      omega
    · push_neg at hs3
      have hw3 : 3 ≤ w := by nlinarith
      have hch : ∀ x : ℕ, 3 ≤ x → 6 * x.choose 3 = x * (x - 1) * (x - 2) := by
        intro x hx
        obtain ⟨y, rfl⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
        have := Nat.descFactorial_eq_factorial_mul_choose (y+3) 3
        simp [Nat.descFactorial, Nat.factorial] at this
        have e1 : y + 3 - 1 = y + 2 := by omega
        have e2 : y + 3 - 2 = y + 1 := by omega
        rw [e1, e2]; linarith
      have hfw : 3 * f ≤ w * Δ := by
        have := Finset.sum_card_inter_le (s := W) (B := F.filter (· ⊆ W)) (n := Δ) (by
          intro p hp
          have := hdeg p hp
          rw [Finset.filter_filter]; exact this)
        rw [Finset.sum_congr rfl (g := fun _ => 3) (by
          intro B hB
          simp only [Finset.mem_filter] at hB
          rw [Finset.inter_eq_right.mpr hB.2, h3 B hB.1])] at this
        simp only [Finset.sum_const, smul_eq_mul] at this
        rw [hf]; linarith
      have hA := hch w hw3
      have hB := hch s hs3
      -- real arithmetic
      have key : b * (w * (w - 1) * (w - 2)) ≤ f * (s * (s - 1) * (s - 2)) := by
        rw [← hA, ← hB]; nlinarith
      clear_value b f s m r w
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 2 := ⟨w - 2, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
      simp only [Nat.add_sub_cancel, show ∀ z, z + 2 - 1 = z + 1 from fun z => by omega] at key
      have hb' : (b:ℝ) * ((w' + 2) * (w' + 1) * w') ≤ f * ((s' + 2) * (s' + 1) * s') := by
        exact_mod_cast key
      have hf' : 3 * (f:ℝ) ≤ (w' + 2) * Δ := by exact_mod_cast hfw
      have hm' : (Δ:ℝ) + 1 ≤ m * m := by exact_mod_cast hm2.le
      have hms' : (m:ℝ) * (s' + 2) ≤ w' + 2 := by exact_mod_cast hms
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hs1 : (1:ℝ) ≤ s' := by exact_mod_cast (show 1 ≤ s' by omega)
      have hw1 : (1:ℝ) ≤ w' := by exact_mod_cast (show 1 ≤ w' by omega)
      -- Δ (s'+1) s' ≤ (w'+1) w'
      have h1 : (m:ℝ) * (s' + 1) ≤ w' + 1 := by nlinarith
      have h2 : (m:ℝ) * s' ≤ w' := by nlinarith
      have h12 : ((m:ℝ) * (s' + 1)) * (m * s') ≤ (w' + 1) * w' := by
        apply mul_le_mul h1 h2 (by positivity) (by positivity)
      have hD : (Δ:ℝ) * ((s' + 1) * s') ≤ (w' + 1) * w' := by
        have : (Δ:ℝ) ≤ m * m := by linarith
        nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ (s' + 1) * s')]
      have hpos : (0:ℝ) < (w' + 2) * (w' + 1) * w' := by positivity
      have hfin : 3 * (b:ℝ) * ((w' + 2) * (w' + 1) * w') ≤
          (s' + 2) * ((w' + 2) * (w' + 1) * w') := by
        calc 3 * (b:ℝ) * ((w' + 2) * (w' + 1) * w') ≤ 3 * f * ((s' + 2) * (s' + 1) * s') := by
              nlinarith
          _ ≤ ((w' + 2) * Δ) * ((s' + 2) * (s' + 1) * s') := by
              apply mul_le_mul_of_nonneg_right hf' (by positivity)
          _ = (w' + 2) * (s' + 2) * (Δ * ((s' + 1) * s')) := by ring
          _ ≤ (w' + 2) * (s' + 2) * ((w' + 1) * w') := by
              apply mul_le_mul_of_nonneg_left hD (by positivity)
          _ = _ := by ring
      have := le_of_mul_le_mul_right hfin hpos
      exact_mod_cast this
  -- conclude
  have h2s : 2 * s ≤ 3 * a := by omega
  clear_value b f s m r w
  subst hm
  have hmm : (r + 1) * (r + 1) ≤ 4 * (Δ + 1) := by
    have e1 : r + 1 ≤ 2 * r := by omega
    have e2 := Nat.mul_le_mul e1 e1
    have e3 : 2 * r * (2 * r) = 4 * r ^ 2 := by ring
    linarith
  have h4 : (r + 1) * (2 * s + 2) ≤ (r + 1) * (3 * a + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : 2 * w < (r + 1) * (3 * a + 2) := by
    have e : (r + 1) * (2 * s + 2) = 2 * ((r + 1) * (s + 1)) := by ring
    linarith
  have h6 : (2 * w) ^ 2 < ((r + 1) * (3 * a + 2)) ^ 2 :=
    Nat.pow_lt_pow_left h5 (by norm_num)
  have h7 : ((r + 1) * (3 * a + 2)) ^ 2 = ((r + 1) * (r + 1)) * (3 * a + 2) ^ 2 := by ring
  have h8 : ((r + 1) * (r + 1)) * (3 * a + 2) ^ 2 ≤ (4 * (Δ + 1)) * (3 * a + 2) ^ 2 :=
    Nat.mul_le_mul_right _ hmm
  have h9 : (2 * w) ^ 2 = 4 * w ^ 2 := by ring
  have h10 : (4 * (Δ + 1)) * (3 * a + 2) ^ 2 = 4 * ((Δ + 1) * (3 * a + 2) ^ 2) := by ring
  rw [h7] at h6
  rw [h9] at h6
  rw [h10] at h8
  have := lt_of_lt_of_le h6 h8
  have := Nat.lt_of_mul_lt_mul_left this
  exact this.le

lemma lt_deg {n t : ℕ} (F : System n) (hF : Linear F) (color : Block F → Fin t)
    (W : Finset (Fin n)) (T : Finset (Fin t))
    (hcol : ∀ B : Block F, B.val ⊆ W → color B ∈ T) (p : Fin n) (hp : p ∈ W) :
    (F.filter (fun B => B ⊆ W ∧ p ∈ B)).card ≤ ∑ i ∈ T,
      (W.filter (fun x => x ≠ p ∧ ∃ B : Block F, B.val ⊆ W ∧ p ∈ B.val ∧ x ∈ B.val ∧
          color B = i)).card := by
  classical
  have hconv : (F.filter (fun B => B ⊆ W ∧ p ∈ B)).card =
      (F.attach.filter (fun B => B.1 ⊆ W ∧ p ∈ B.1)).card := by
    refine (Finset.card_bij (fun (B : {x // x ∈ F}) _ => B.1) ?_ ?_ ?_).symm
    · intro B hB; simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hB ⊢
      exact ⟨B.2, hB⟩
    · intro B _ D _ h; exact Subtype.ext h
    · intro B hB; simp only [Finset.mem_filter] at hB
      exact ⟨⟨B, hB.1⟩, by simp [hB.2], rfl⟩
  rw [hconv, Finset.card_eq_sum_card_fiberwise (f := color) (t := T)
    (fun B hB => hcol B (Finset.mem_filter.mp hB).2.1)]
  apply Finset.sum_le_sum
  intro i hi
  let oth : Finset (Fin n) → Fin n := fun D =>
    if h : (D.erase p).Nonempty then (D.erase p).min' h else p
  have hoth : ∀ B : Block F, p ∈ B.1 → oth B.1 ∈ B.1.erase p := by
    intro B hpB
    have hne : (B.1.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hpB, hF.1 B.1 B.2]; norm_num
    simp only [oth, dif_pos hne]
    exact Finset.min'_mem _ _
  apply Finset.card_le_card_of_injOn (fun B => oth B.1)
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_attach, true_and,
      Set.mem_setOf_eq] at hB ⊢
    have h1 := hoth B hB.1.2
    rw [Finset.mem_erase] at h1
    exact ⟨hB.1.1 h1.2, h1.1, B, hB.1.1, hB.1.2, h1.2, hB.2⟩
  · intro B hB D hD hBD
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_attach, true_and,
      Set.mem_setOf_eq] at hB hD
    have h1 := hoth B hB.1.2
    have h2 := hoth D hD.1.2
    simp only at hBD
    rw [hBD] at h1
    by_contra hne
    have hne' : B.1 ≠ D.1 := fun h => hne (Subtype.ext h)
    have hle := hF.2 B.1 B.2 D.1 D.2 hne'
    rw [Finset.mem_erase] at h1 h2
    have hsub : ({p, oth D.1} : Finset (Fin n)) ⊆ B.1 ∩ D.1 := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hB.1.2, hD.1.2⟩
      · exact Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm h1.1)] at this
    omega

lemma lt_ind (t : ℕ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n a : ℕ, ∀ F : System n, Linear F →
      ∀ color : Block F → Fin t, (∀ p D, ¬ Sail color Finset.univ p D) →
      ∀ W : Finset (Fin n), ∀ T : Finset (Fin t), T.card ≤ k →
      (∀ B : Block F, B.val ⊆ W → color B ∈ T) →
      (∀ S ⊆ W, (∀ B ∈ F, ¬ B ⊆ S) → S.card ≤ a) →
      (W.card : ℝ) ≤ C * (a : ℝ) ^ (2 - ((2 : ℝ) ^ k)⁻¹) := by
  induction k with
  | zero =>
    refine ⟨1, le_refl _, ?_⟩
    intro n a F hF color hns W T hT hcol hind
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    have hW : (∀ B ∈ F, ¬ B ⊆ W) := by
      intro B hB hBW
      have := hcol ⟨B, hB⟩ hBW
      simp [hT0] at this
    have := hind W (le_refl _) hW
    norm_num
    exact_mod_cast this
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨25 * ((k + 1) * C + 1), by nlinarith, ?_⟩
    intro n a F hF color hns W T hT hcol hind
    set e : ℝ := 2 - ((2 : ℝ) ^ k)⁻¹ with he
    set e' : ℝ := 2 - ((2 : ℝ) ^ (k + 1))⁻¹ with he'
    -- neighbourhood bound
    have hN : ∀ p ∈ W, ∀ i ∈ T,
        ((W.filter (fun x => x ≠ p ∧ ∃ B : Block F, B.val ⊆ W ∧ p ∈ B.val ∧ x ∈ B.val ∧
          color B = i)).card : ℝ) ≤ C * (a : ℝ) ^ e := by
      intro p hp i hi
      apply h n a F hF color hns _ (T.erase i)
      · rw [Finset.card_erase_of_mem hi]; omega
      · intro B hB
        have hBW : B.val ⊆ W := hB.trans (Finset.filter_subset _ _)
        refine Finset.mem_erase.mpr ⟨?_, hcol B hBW⟩
        intro hBi
        apply hns p B
        refine ⟨Finset.mem_univ _, ?_, Finset.subset_univ _, ?_⟩
        · intro hpB
          have := hB hpB
          simp at this
        · intro x hx
          have := hB hx
          simp only [Finset.mem_filter] at this
          obtain ⟨_, _, B', h1, h2, h3, h4⟩ := this
          exact ⟨B', h2, h3, Finset.subset_univ _, h4.trans hBi.symm⟩
      · intro S hS hS2
        exact hind S (hS.trans (Finset.filter_subset _ _)) hS2
    have hae : (0:ℝ) ≤ (a:ℝ) ^ e := by positivity
    have hdegR : ∀ p ∈ W, ((F.filter (fun B => B ⊆ W ∧ p ∈ B)).card : ℝ) ≤
        (k + 1) * C * (a : ℝ) ^ e := by
      intro p hp
      have h1 := lt_deg F hF color W T hcol p hp
      have h2 : ((F.filter (fun B => B ⊆ W ∧ p ∈ B)).card : ℝ) ≤ ∑ i ∈ T, C * (a : ℝ) ^ e := by
        have h1' : ((F.filter (fun B => B ⊆ W ∧ p ∈ B)).card : ℝ) ≤ ∑ i ∈ T,
            ((W.filter (fun x => x ≠ p ∧ ∃ B : Block F, B.val ⊆ W ∧ p ∈ B.val ∧ x ∈ B.val ∧
              color B = i)).card : ℝ) := by exact_mod_cast h1
        refine le_trans h1' ?_
        exact Finset.sum_le_sum (fun i hi => hN p hp i hi)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have hTr : (T.card : ℝ) ≤ k + 1 := by exact_mod_cast hT
      have hCa : 0 ≤ C * (a:ℝ) ^ e := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hTr hCa]
    set Δ := W.sup (fun p => (F.filter (fun B => B ⊆ W ∧ p ∈ B)).card) with hΔ
    have hΔR : (Δ : ℝ) ≤ (k + 1) * C * (a : ℝ) ^ e := by
      rcases W.eq_empty_or_nonempty with hW | hW
      · rw [hΔ, hW]; simp; positivity
      · obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup W hW
          (fun p => (F.filter (fun B => B ⊆ W ∧ p ∈ B)).card)
        rw [hΔ, hpe]; exact hdegR p hp
    have hkey := lt_key F hF.1 W Δ a (fun p hp => Finset.le_sup (f := fun p =>
      (F.filter (fun B => B ⊆ W ∧ p ∈ B)).card) hp) hind
    have hC' : (1:ℝ) ≤ 25 * ((k + 1) * C + 1) := by nlinarith
    rcases Nat.eq_zero_or_pos a with ha0 | ha1
    · have hW0 : W.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have := hind {x} (by simpa using hx) (by
          intro B hB hBx
          have := Finset.card_le_card hBx
          rw [hF.1 B hB] at this; simp at this)
        simp [ha0] at this
      rw [hW0]; simp; positivity
    · have haR : (1:ℝ) ≤ a := by exact_mod_cast ha1
      have hapos : (0:ℝ) < a := by linarith
      have he0 : 0 ≤ e := by
        rw [he]
        have : ((2:ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        linarith
      have hae1 : (1:ℝ) ≤ (a:ℝ) ^ e := Real.one_le_rpow haR he0
      have hee : e' + e' = 2 + e := by
        rw [he, he', pow_succ]; field_simp; ring
      have hX : (a:ℝ) ^ e' * (a:ℝ) ^ e' = (a:ℝ) ^ 2 * (a:ℝ) ^ e := by
        rw [← Real.rpow_add hapos, hee, Real.rpow_add hapos]; norm_num
      have hkeyR : ((W.card : ℝ)) ^ 2 ≤ ((Δ:ℝ) + 1) * (3 * a + 2) ^ 2 := by
        exact_mod_cast hkey
      have h32 : ((3:ℝ) * a + 2) ^ 2 ≤ 25 * (a:ℝ) ^ 2 := by nlinarith
      have hΔ1 : (Δ:ℝ) + 1 ≤ ((k + 1) * C + 1) * (a:ℝ) ^ e := by nlinarith
      have hXpos : (0:ℝ) ≤ (a:ℝ) ^ e' := by positivity
      have hsq : ((W.card : ℝ)) ^ 2 ≤ (25 * ((k + 1) * C + 1) * (a:ℝ) ^ e') ^ 2 := by
        have : ((W.card : ℝ)) ^ 2 ≤ 25 * ((k + 1) * C + 1) * ((a:ℝ) ^ e' * (a:ℝ) ^ e') := by
          rw [hX]
          calc ((W.card : ℝ)) ^ 2 ≤ ((Δ:ℝ) + 1) * (3 * a + 2) ^ 2 := hkeyR
            _ ≤ (((k + 1) * C + 1) * (a:ℝ) ^ e) * (25 * (a:ℝ) ^ 2) := by
                apply mul_le_mul hΔ1 h32 (by positivity) (by positivity)
            _ = _ := by ring
        nlinarith [mul_nonneg hXpos hXpos]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq
end

theorem Prove2MeMulticolorSteinerSails.linear_threshold_proof (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n a : ℕ, ∀ F : System n, Linear F →
      (∀ S : Finset (Fin n), (∀ B ∈ F, ¬ B ⊆ S) → S.card ≤ a) →
      ∀ color : Block F → Fin t, sailCount color Finset.univ=0 →
        (n : ℝ) ≤ C*(a : ℝ)^(2-((2 : ℝ)^t)⁻¹) := by
  obtain ⟨C, hC, h⟩ := lt_ind t t
  refine ⟨C, by linarith, ?_⟩
  intro n a F hF hind color hsail
  have hns : ∀ p D, ¬ Sail color Finset.univ p D := by
    intro p D hpD
    have hfin : Set.Finite {z : Fin n × Block F | Sail color Finset.univ z.1 z.2} :=
      Set.toFinite _
    rw [sailCount, Set.ncard_eq_zero hfin] at hsail
    have : (p, D) ∈ ({z : Fin n × Block F | Sail color Finset.univ z.1 z.2} : Set _) := hpD
    rw [hsail] at this
    exact this
  have := h n a F hF color hns Finset.univ Finset.univ (by simp) (by simp)
    (fun S _ hS => hind S hS)
  simpa using this

