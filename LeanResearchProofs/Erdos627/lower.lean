/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos627.Defs

/-! Proof of `Erdos627.erdos_627.variants.lower`, as written by the harness's prover (helper lemmas verbatim). -/

public section

open Filter SimpleGraph
open scoped Topology Asymptotics
namespace Erdos627

section
lemma e627_card_A_le {β : Type*} [DecidableEq β] (P T : Finset β) (hTP : T ⊆ P)
    [DecidablePred fun E : Finset β => T ⊆ E] :
    (P.powerset.filter (fun E => T ⊆ E)).card ≤ 2 ^ (P.card - T.card) := by
  rw [← Finset.card_Icc_finset hTP]
  apply Finset.card_le_card
  intro E hE
  rw [Finset.mem_filter, Finset.mem_powerset] at hE
  rw [Finset.mem_Icc]
  exact ⟨hE.2, hE.1⟩

lemma e627_card_B_le {β : Type*} [DecidableEq β] (P T : Finset β) (hTP : T ⊆ P)
    [DecidablePred fun E : Finset β => Disjoint T E] :
    (P.powerset.filter (fun E => Disjoint T E)).card ≤ 2 ^ (P.card - T.card) := by
  have h1 : (P \ T).card + T.card = P.card := by
    first
    | exact Finset.card_sdiff_add_card_eq_card hTP
    | (rw [Finset.card_sdiff_add_card, Finset.union_eq_left.mpr hTP])
    | (have h := Finset.card_sdiff_add_card_inter P T
       rw [Finset.inter_eq_right.mpr hTP] at h
       exact h)
  have h2 : (P.powerset.filter (fun E => Disjoint T E)).card ≤ (P \ T).powerset.card := by
    apply Finset.card_le_card
    intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_sdiff]
    exact ⟨hE.1 hx, fun hxT => Finset.disjoint_left.mp hE.2 hxT hx⟩
  rw [Finset.card_powerset] at h2
  have h3 : (P \ T).card = P.card - T.card := by omega
  rw [h3] at h2
  exact h2

lemma e627_count_core {ι β : Type*} [DecidableEq β] (P : Finset β) (I : Finset ι)
    (T : ι → Finset β) (c : ℕ) (hT : ∀ i ∈ I, T i ⊆ P) (hc : ∀ i ∈ I, (T i).card = c)
    (h : 2 * I.card < 2 ^ c) :
    ∃ E : Finset β, ∀ i ∈ I, ¬ (T i ⊆ E) ∧ ¬ Disjoint (T i) E := by
  classical
  rcases I.eq_empty_or_nonempty with hI | ⟨i0, hi0⟩
  · refine ⟨∅, fun i hi => ?_⟩
    rw [hI] at hi
    simp at hi
  have hcP : c ≤ P.card := by
    rw [← hc i0 hi0]
    exact Finset.card_le_card (hT i0 hi0)
  by_contra hcon
  have hsub : P.powerset ⊆ I.biUnion (fun i => P.powerset.filter (fun E => T i ⊆ E) ∪
      P.powerset.filter (fun E => Disjoint (T i) E)) := by
    intro E hE
    by_contra hEB
    apply hcon
    refine ⟨E, fun i hi => ⟨fun h1 => hEB ?_, fun h2 => hEB ?_⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hE, h1⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hE, h2⟩)⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_powerset] at h1
  have h2 := Finset.card_biUnion_le (s := I) (t := fun i => P.powerset.filter
    (fun E => T i ⊆ E) ∪ P.powerset.filter (fun E => Disjoint (T i) E))
  have h3 : ∑ i ∈ I, (P.powerset.filter (fun E => T i ⊆ E) ∪
      P.powerset.filter (fun E => Disjoint (T i) E)).card ≤
      ∑ _i ∈ I, 2 * 2 ^ (P.card - c) := by
    apply Finset.sum_le_sum
    intro i hi
    calc (P.powerset.filter (fun E => T i ⊆ E) ∪
          P.powerset.filter (fun E => Disjoint (T i) E)).card
        ≤ (P.powerset.filter (fun E => T i ⊆ E)).card +
          (P.powerset.filter (fun E => Disjoint (T i) E)).card := Finset.card_union_le _ _
      _ ≤ 2 ^ (P.card - (T i).card) + 2 ^ (P.card - (T i).card) :=
          Nat.add_le_add (e627_card_A_le P (T i) (hT i hi)) (e627_card_B_le P (T i) (hT i hi))
      _ = 2 * 2 ^ (P.card - c) := by rw [hc i hi]; ring
  rw [Finset.sum_const, smul_eq_mul] at h3
  have h4 : 2 ^ P.card = 2 ^ c * 2 ^ (P.card - c) := by
    rw [← pow_add]; congr 1; omega
  have hX : 0 < 2 ^ (P.card - c) := by positivity
  have h5 := le_trans h1 (le_trans h2 h3)
  rw [h4] at h5
  generalize 2 ^ (P.card - c) = X at hX h5
  generalize 2 ^ c = Y at h h5
  nlinarith [mul_lt_mul_of_pos_right h hX]

lemma e627_exists_good (n k : ℕ) (h : 2 * n.choose k < 2 ^ (k.choose 2)) :
    ∃ E : Finset (Finset (Fin n)), ∀ S : Finset (Fin n), S.card = k →
      ¬ (S.powersetCard 2 ⊆ E) ∧ ¬ Disjoint (S.powersetCard 2) E := by
  classical
  obtain ⟨E, hE⟩ := e627_count_core ((Finset.univ : Finset (Fin n)).powersetCard 2)
    ((Finset.univ : Finset (Fin n)).powersetCard k) (fun S => S.powersetCard 2) (k.choose 2)
    (fun S _ => by
      show S.powersetCard 2 ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2
      intro x hx
      rw [Finset.mem_powersetCard] at hx ⊢
      exact ⟨Finset.subset_univ x, hx.2⟩)
    (fun S hS => by
      show (S.powersetCard 2).card = k.choose 2
      rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hS).2])
    (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact h)
  exact ⟨E, fun S hS => hE S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)⟩

lemma e627_exists_sub {α : Type*} (s : Finset α) (m : ℕ) (h : m ≤ s.card) :
    ∃ S ⊆ s, S.card = m := by
  first
  | exact Finset.exists_subset_card_eq h
  | exact Finset.exists_smaller_set s m h
  | (classical
     obtain ⟨S, hS⟩ := (Finset.powersetCard_nonempty (s := s) (n := m)).mpr h
     exact ⟨S, (Finset.mem_powersetCard.mp hS).1, (Finset.mem_powersetCard.mp hS).2⟩)

lemma e627_exists_graph (n a : ℕ) (h : 2 * n.choose (a + 1) < 2 ^ ((a + 1).choose 2)) :
    ∃ G : SimpleGraph (Fin n),
      (∀ s : Finset (Fin n), G.IsClique (s : Set (Fin n)) → s.card ≤ a) ∧
      (∀ s : Finset (Fin n), (∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j) → s.card ≤ a) := by
  classical
  obtain ⟨E, hE⟩ := e627_exists_good n (a + 1) h
  refine ⟨SimpleGraph.fromRel (fun i j : Fin n => ({i, j} : Finset (Fin n)) ∈ E), ?_, ?_⟩
  · intro s hs
    by_contra hlt
    push_neg at hlt
    obtain ⟨S, hSs, hSc⟩ := e627_exists_sub s (a + 1) (by omega)
    apply (hE S hSc).1
    intro x hx
    rw [Finset.mem_powersetCard] at hx
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hx.2
    have hu : u ∈ s := hSs (hx.1 (Finset.mem_insert_self u {v}))
    have hv : v ∈ s := hSs (hx.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    have hadj := hs (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h1 | h1
    · exact h1
    · rw [Finset.pair_comm]; exact h1
  · intro s hs
    by_contra hlt
    push_neg at hlt
    obtain ⟨S, hSs, hSc⟩ := e627_exists_sub s (a + 1) (by omega)
    apply (hE S hSc).2
    rw [Finset.disjoint_left]
    intro x hx hxE
    rw [Finset.mem_powersetCard] at hx
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hx.2
    have hu : u ∈ s := hSs (hx.1 (Finset.mem_insert_self u {v}))
    have hv : v ∈ s := hSs (hx.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    apply hs u hu v hv
    rw [SimpleGraph.fromRel_adj]
    exact ⟨huv, Or.inl hxE⟩

lemma e627_choose_cond (n L : ℕ) (hL : n < 2 ^ (L + 1)) :
    2 * n.choose (2 * L + 2 + 1) < 2 ^ ((2 * L + 2 + 1).choose 2) := by
  have hc2 : (2 * L + 2 + 1).choose 2 = (L + 1) * (2 * L + 2 + 1) := by
    rw [Nat.choose_two_right]
    have h : (2 * L + 2 + 1) * (2 * L + 2 + 1 - 1) = 2 * ((L + 1) * (2 * L + 2 + 1)) := by
      rw [show 2 * L + 2 + 1 - 1 = 2 * (L + 1) by omega]; ring
    rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hc2, pow_mul]
  have h1 : (2 * L + 2 + 1).factorial * n.choose (2 * L + 2 + 1) ≤ n ^ (2 * L + 2 + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have h2 : 2 ≤ (2 * L + 2 + 1).factorial := by
    have h := Nat.factorial_le (show 2 ≤ 2 * L + 2 + 1 by omega)
    have h22 : Nat.factorial 2 = 2 := by
      first
      | rfl
      | exact Nat.factorial_two
    rw [h22] at h
    exact h
  have h3 : n ^ (2 * L + 2 + 1) < (2 ^ (L + 1)) ^ (2 * L + 2 + 1) := by
    first
    | exact Nat.pow_lt_pow_left hL (by omega)
    | exact pow_lt_pow_left₀ hL (Nat.zero_le _) (by omega)
  calc 2 * n.choose (2 * L + 2 + 1) ≤ (2 * L + 2 + 1).factorial * n.choose (2 * L + 2 + 1) :=
        Nat.mul_le_mul h2 (le_refl _)
    _ ≤ n ^ (2 * L + 2 + 1) := h1
    _ < (2 ^ (L + 1)) ^ (2 * L + 2 + 1) := h3

lemma e627_ratio_ge (n a : ℕ) (hn : 0 < n) (ha : 0 < a)
    (h : 2 * n.choose (a + 1) < 2 ^ ((a + 1).choose 2)) :
    (n : ℝ) / (a : ℝ) ^ 2 ≤ maxChromaticCliqueRatio n := by
  classical
  obtain ⟨G, hcl, hind⟩ := e627_exists_graph n a h
  have hc : G.IsClique (({(⟨0, hn⟩ : Fin n)} : Finset (Fin n)) : Set (Fin n)) := by
    first
    | (intro u hu v hv huv
       simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
       exact absurd (hu.trans hv.symm) huv)
    | (simp; done)
  have hω1 : 1 ≤ G.cliqueNum := by
    have key : ({(⟨0, hn⟩ : Fin n)} : Finset (Fin n)).card ≤ G.cliqueNum := by
      first
      | exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hc)
      | exact hc.card_le_cliqueNum
      | exact SimpleGraph.IsClique.card_le_cliqueNum hc
      | (unfold SimpleGraph.cliqueNum
         apply le_csSup
         · refine ⟨n, fun m hm => ?_⟩
           obtain ⟨s, hs⟩ := hm
           rw [← hs.2]
           exact (Finset.card_le_univ s).trans (by simp)
         · exact ⟨_, hc, rfl⟩)
    rw [Finset.card_singleton] at key
    exact key
  have hωa : G.cliqueNum ≤ a := by
    first
    | (obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
       rw [← hs.2]
       exact hcl s hs.1)
    | (unfold SimpleGraph.cliqueNum
       apply csSup_le
       · exact ⟨0, ∅, by simp⟩
       · rintro m ⟨s, hs⟩
         rw [← hs.2]
         exact hcl s hs.1)
  have hχ : n ≤ G.chromaticNumber.toNat * a := by
    have hcol : G.Colorable G.chromaticNumber.toNat := by
      first
      | exact G.colorable_chromaticNumber_of_fintype
      | exact SimpleGraph.colorable_chromaticNumber G.colorable_of_fintype
    obtain ⟨C⟩ := hcol
    have hsum : (Finset.univ : Finset (Fin n)).card = ∑ b : Fin G.chromaticNumber.toNat,
        ((Finset.univ : Finset (Fin n)).filter fun v => C v = b).card := by
      first
      | exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
      | exact Finset.card_eq_sum_card_fiberwise (by intros; exact Finset.mem_univ _)
      | exact Finset.card_eq_sum_card_fiberwise (by intros; simp)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hb : ∀ b ∈ (Finset.univ : Finset (Fin G.chromaticNumber.toNat)),
        ((Finset.univ : Finset (Fin n)).filter fun v => C v = b).card ≤ a := by
      intro b _
      apply hind
      intro i hi j hj hadj
      rw [Finset.mem_filter] at hi hj
      have hne : C i ≠ C j := by
        first
        | exact C.valid hadj
        | exact C.map_rel hadj
      exact hne (hi.2.trans hj.2.symm)
    calc n = _ := hsum
      _ ≤ ∑ _b : Fin G.chromaticNumber.toNat, a := Finset.sum_le_sum hb
      _ = G.chromaticNumber.toNat * a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  haveI : Finite (SimpleGraph (Fin n)) := by
    first
    | infer_instance
    | exact Finite.of_injective (fun G : SimpleGraph (Fin n) => G.Adj)
        (fun G H h => SimpleGraph.ext h)
  have hle : (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤
      maxChromaticCliqueRatio n := by
    unfold maxChromaticCliqueRatio
    exact le_ciSup (f := fun G : SimpleGraph (Fin n) =>
      (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)) (Set.finite_range _).bddAbove G
  refine le_trans ?_ hle
  have hωpos : (0 : ℝ) < G.cliqueNum := by exact_mod_cast hω1
  have hapos : (0 : ℝ) < (a : ℝ) ^ 2 := pow_pos (by exact_mod_cast ha) 2
  have h1 : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * a := by exact_mod_cast hχ
  have h2 : (G.cliqueNum : ℝ) ≤ a := by exact_mod_cast hωa
  first
  | rw [div_le_div_iff₀ hapos hωpos]
  | rw [div_le_div_iff hapos hωpos]
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg a)]
end

/--
Erdős [Er67c] proved the lower bound
$$f(n) \geq \left(\frac{1}{4} + o(1)\right) \frac{n}{(\log_2 n)^2}.$$
-/
theorem erdos_627.variants.lower_proof :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 n ^ 2) ≤ maxChromaticCliqueRatio n := by
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 3 / (4 * ε) ≤ (M : ℝ) := ⟨⌈3 / (4 * ε)⌉₊, Nat.le_ceil _⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (M + 1))] with n hn
  have hpos2 : 0 < 2 ^ (M + 1) := by positivity
  have hnpos : 0 < n := lt_of_lt_of_le hpos2 hn
  have hLM : M + 1 ≤ Nat.log 2 n := by
    first
    | exact Nat.le_log_of_pow_le (by norm_num) hn
    | exact (Nat.pow_le_iff_le_log (by norm_num) (by omega)).mp hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := by
    first
    | exact Nat.lt_pow_succ_log_self (by norm_num) n
    | exact Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have hpowle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  generalize Nat.log 2 n = L at hLM hlt hpowle
  have hf := e627_ratio_ge n (2 * L + 2) hnpos (by omega) (e627_choose_cond n L hlt)
  have hcast : ((2 * L + 2 : ℕ) : ℝ) = 2 * (L : ℝ) + 2 := by
    first
    | norm_num
    | (push_cast; ring)
    | simp
  rw [hcast] at hf
  refine le_trans ?_ hf
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hML : 3 / (4 * ε) ≤ (L : ℝ) := by
    have : (M : ℝ) ≤ L := by exact_mod_cast (show M ≤ L by omega)
    linarith
  have h4ε : (0 : ℝ) < 4 * ε := by linarith
  have h3 : 3 ≤ (L : ℝ) * (4 * ε) := by
    first
    | exact (div_le_iff₀ h4ε).mp hML
    | exact (div_le_iff h4ε).mp hML
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hp : ((2 : ℝ) ^ L) ≤ n := by exact_mod_cast hpowle
  have hx : (L : ℝ) ≤ Real.logb 2 n := by
    first
    | (rw [Real.le_logb_iff_rpow_le (by norm_num) hnR, Real.rpow_natCast]; exact hp)
    | (have hq : Real.logb 2 ((2 : ℝ) ^ L) = L := by simp [Real.logb_pow]
       have hm := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hp
       linarith)
    | (have hq : Real.logb 2 ((2 : ℝ) ^ L) = L := by simp [Real.logb_pow]
       have hm := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
       linarith)
  have hx2 : (L : ℝ) ^ 2 ≤ Real.logb 2 n ^ 2 := by
    first
    | exact pow_le_pow_left₀ hL0 hx 2
    | nlinarith
  have key : (1 / 4 - ε) * (2 * (L : ℝ) + 2) ^ 2 ≤ (L : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (le_of_lt hε) hL0, mul_le_mul_of_nonneg_right h3 hL0]
  have hxpos : 0 < Real.logb 2 n := by linarith
  have hn0 : (0 : ℝ) ≤ n := le_of_lt hnR
  rw [mul_div_assoc']
  first
  | rw [div_le_div_iff₀ (pow_pos hxpos 2) (by positivity)]
  | rw [div_le_div_iff (pow_pos hxpos 2) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (key.trans hx2) hn0]

end Erdos627
