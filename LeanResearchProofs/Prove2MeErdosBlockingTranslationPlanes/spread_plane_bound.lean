/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeErdosBlockingTranslationPlanes.Defs

/-!
Proof of `Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound`, as the harness's prover wrote it; the final theorem is renamed
`Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound_proof`.
-/

public section

open Prove2MeErdosBlockingTranslationPlanes

open scoped BigOperators

section
open Classical in
theorem spread_card_aux {K : Type*} [Field K] [Fintype K] (e : ℕ)
    (S : Finset (Submodule K (Fin (2*e) → K))) (hS : Spread S) :
    S.card * (Fintype.card K ^ e - 1) = Fintype.card K ^ (2*e) - 1 := by
  have hD : ∀ D ∈ S, (Finset.univ.filter (fun v : Fin (2*e) → K => v ∈ D ∧ v ≠ 0)).card
      = Fintype.card K ^ e - 1 := by
    intro D hDS
    have h1 : (Finset.univ.filter (fun v : Fin (2*e) → K => v ∈ D)).card = Fintype.card K ^ e := by
      have := Module.natCard_eq_pow_finrank (K := K) (V := D)
      rw [hS.1 D hDS, Nat.card_eq_fintype_card (α := K)] at this
      rw [← this, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Finset.univ.filter (fun v : Fin (2*e) → K => v ∈ D ∧ v ≠ 0)
        = (Finset.univ.filter (fun v : Fin (2*e) → K => v ∈ D)).erase 0 := by
      ext v; simp [and_comm]
    rw [h2, Finset.card_erase_of_mem (by simp), h1]
  have hU : Finset.univ.filter (fun v : Fin (2*e) → K => v ≠ 0)
      = S.biUnion (fun D => Finset.univ.filter (fun v : Fin (2*e) → K => v ∈ D ∧ v ≠ 0)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hv
      obtain ⟨D, ⟨hDS, hvD⟩, _⟩ := hS.2 v hv
      exact ⟨D, hDS, hvD, hv⟩
    · rintro ⟨D, _, _, hv⟩; exact hv
  have hcard := congrArg Finset.card hU
  rw [Finset.card_biUnion, Finset.sum_congr rfl hD, Finset.sum_const, smul_eq_mul] at hcard
  · rw [← hcard, Finset.filter_ne', Finset.card_erase_of_mem (by simp), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  · intro D₁ h₁ D₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨D, _, huniq⟩ := hS.2 v hv1.2
    exact hne ((huniq D₁ ⟨h₁, hv1.1⟩).trans (huniq D₂ ⟨h₂, hv2.1⟩).symm)

/- subspace of `V × K` attached to a plane point (projective model). -/
def ptSub {K : Type*} [Field K] {e : ℕ} {S : Finset (Submodule K (Fin (2*e) → K))} :
    Point S → Set ((Fin (2*e) → K) × K)
  | .inl v => {x | ∃ k : K, x = (k • v, k)}
  | .inr D => {x | x.1 ∈ D.val ∧ x.2 = 0}

theorem ptSub_cover {K : Type*} [Field K] {e : ℕ} {S : Finset (Submodule K (Fin (2*e) → K))}
    (D : Direction S) (a : Fin (2*e) → K) (x : (Fin (2*e) → K) × K)
    (hx : x.1 - x.2 • a ∈ D.val) :
    ∃ P ∈ projectiveLine D a, x ∈ ptSub P := by
  by_cases h2 : x.2 = 0
  · refine ⟨.inr D, rfl, ?_⟩
    simp only [h2, zero_smul, sub_zero] at hx
    exact ⟨hx, h2⟩
  · refine ⟨.inl (x.2⁻¹ • x.1), ?_, ?_⟩
    · show x.2⁻¹ • x.1 - a ∈ D.val
      have : x.2⁻¹ • x.1 - a = x.2⁻¹ • (x.1 - x.2 • a) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [this]; exact D.val.smul_mem _ hx
    · refine ⟨x.2, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ h2, one_smul]

theorem ptSub_sub {K : Type*} [Field K] {e : ℕ} {S : Finset (Submodule K (Fin (2*e) → K))}
    (D : Direction S) (a : Fin (2*e) → K) (P : Point S) (hP : P ∈ projectiveLine D a)
    (x : (Fin (2*e) → K) × K) (hx : x ∈ ptSub P) : x.1 - x.2 • a ∈ D.val := by
  rcases P with v | E
  · obtain ⟨k, rfl⟩ := hx
    have hv : v - a ∈ D.val := hP
    have : k • v - k • a = k • (v - a) := (smul_sub k v a).symm
    simpa [this] using D.val.smul_mem k hv
  · have hE : E = D := hP
    subst hE
    obtain ⟨h1, h2⟩ := hx
    simpa [h2] using h1

theorem ptSub_disj {K : Type*} [Field K] {e : ℕ} {S : Finset (Submodule K (Fin (2*e) → K))}
    (hS : Spread S) (P Q : Point S) (hPQ : P ≠ Q)
    (x : (Fin (2*e) → K) × K) (hP : x ∈ ptSub P) (hQ : x ∈ ptSub Q) : x = 0 := by
  rcases P with v | E <;> rcases Q with w | F
  · obtain ⟨k, rfl⟩ := hP
    obtain ⟨k', hk'⟩ := hQ
    simp only [Prod.mk.injEq] at hk'
    obtain ⟨h1, rfl⟩ := hk'
    by_cases hk : k = 0
    · simp [hk]
    · exfalso; apply hPQ
      have : v = w := by
        have := congrArg (fun y => k⁻¹ • y) h1
        simpa [smul_smul, inv_mul_cancel₀ hk] using this
      rw [this]
  · obtain ⟨k, rfl⟩ := hP
    obtain ⟨_, h2⟩ := hQ
    simp only at h2
    simp [h2]
  · obtain ⟨k, rfl⟩ := hQ
    obtain ⟨_, h2⟩ := hP
    simp only at h2
    simp [h2]
  · obtain ⟨h1, h2⟩ := hP
    obtain ⟨h1', _⟩ := hQ
    by_contra hx
    have hx1 : x.1 ≠ 0 := by
      intro h; apply hx; exact Prod.ext h h2
    obtain ⟨G, _, hG⟩ := hS.2 x.1 hx1
    apply hPQ
    have e1 := hG E.val ⟨E.2, h1⟩
    have e2 := hG F.val ⟨F.2, h1'⟩
    congr 1
    exact Subtype.ext (e1.trans e2.symm)

theorem ptSub_nsmul {K : Type*} [Field K] {e : ℕ} {S : Finset (Submodule K (Fin (2*e) → K))}
    (P : Point S) (x : (Fin (2*e) → K) × K) (hx : x ∈ ptSub P) (j : ℕ) : j • x ∈ ptSub P := by
  rcases P with v | E
  · obtain ⟨k, rfl⟩ := hx
    refine ⟨j • k, ?_⟩
    rw [Prod.smul_mk, smul_assoc]
  · obtain ⟨h1, h2⟩ := hx
    refine ⟨?_, ?_⟩
    · simpa using E.val.toAddSubmonoid.nsmul_mem h1 j
    · simp [h2]

open Classical in
theorem count_le {K : Type*} [Field K] [Fintype K] {e : ℕ} {S : Finset (Submodule K (Fin (2*e) → K))}
    (p : ℕ) (hp : p.Prime) [CharP K p] (hS : Spread S)
    (U : AddSubgroup ((Fin (2*e) → K) × K)) (L : Set ((Fin (2*e) → K) × K))
    (h0 : (0 : (Fin (2*e) → K) × K) ∈ L) (T : Finset (Point S))
    (hT : ∀ P ∈ T, ∃ x ∈ U, x ≠ 0 ∧ x ∈ ptSub P) (hL : ∀ P ∈ T, ptSub P ⊆ L) :
    T.card * (p - 1) + 1 ≤ (Finset.univ.filter (fun x => x ∈ U ∧ x ∈ L)).card := by
  choose f hfU hf0 hfP using hT
  let g : Point S × ℕ → (Fin (2*e) → K) × K := fun q => if h : q.1 ∈ T then q.2 • f q.1 h else 0
  have hcast : ∀ j : ℕ, 1 ≤ j → j ≤ p - 1 → (j : K) ≠ 0 := by
    intro j h1 h2 hj
    rw [CharP.cast_eq_zero_iff K p] at hj
    have := Nat.le_of_dvd (by omega) hj
    have := hp.two_le
    omega
  have hne : ∀ P (h : P ∈ T) (j : ℕ), 1 ≤ j → j ≤ p - 1 → j • f P h ≠ 0 := by
    intro P h j h1 h2
    rw [← Nat.cast_smul_eq_nsmul K]
    exact smul_ne_zero (hcast j h1 h2) (hf0 P h)
  have key : (T ×ˢ Finset.Icc 1 (p-1)).card ≤
      ((Finset.univ.filter (fun x => x ∈ U ∧ x ∈ L)).erase 0).card := by
    apply Finset.card_le_card_of_injOn g
    · rintro ⟨P, j⟩ hq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hq
      obtain ⟨hPT, hj1, hj2⟩ := hq
      simp only [Finset.coe_erase, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_diff,
        Set.mem_setOf_eq, Set.mem_singleton_iff, g, dif_pos hPT]
      exact ⟨⟨U.nsmul_mem (hfU P hPT) j, hL P hPT (ptSub_nsmul P _ (hfP P hPT) j)⟩,
        hne P hPT j hj1 hj2⟩
    · rintro ⟨P, j⟩ hq ⟨Q, j'⟩ hq' hgq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hq hq'
      obtain ⟨hPT, hj1, hj2⟩ := hq
      obtain ⟨hQT, hj1', hj2'⟩ := hq'
      simp only [g, dif_pos hPT, dif_pos hQT] at hgq
      by_cases hPQ : P = Q
      · subst hPQ
        rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K] at hgq
        have h3 : ((j : K) - (j' : K)) • f P hPT = 0 := by rw [sub_smul, hgq, sub_self]
        rcases smul_eq_zero.mp h3 with h4 | h4
        · have h5 : (j : K) = (j' : K) := sub_eq_zero.mp h4
          rw [CharP.natCast_eq_natCast K p] at h5
          have := hp.two_le
          have : j = j' := by
            unfold Nat.ModEq at h5
            rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h5
          rw [this]
        · exact absurd h4 (hf0 P hPT)
      · exfalso
        apply hne P hPT j hj1 hj2
        apply ptSub_disj hS P Q hPQ
        · exact ptSub_nsmul P _ (hfP P hPT) j
        · rw [hgq]; exact ptSub_nsmul Q _ (hfP Q hQT) j'
  have h0m : (0 : (Fin (2*e) → K) × K) ∈ Finset.univ.filter (fun x => x ∈ U ∧ x ∈ L) := by
    simp [U.zero_mem, h0]
  rw [Finset.card_product, Nat.card_Icc, Finset.card_erase_of_mem h0m] at key
  have : 1 ≤ (Finset.univ.filter (fun x => x ∈ U ∧ x ∈ L)).card := Finset.card_pos.mpr ⟨0, h0m⟩
  have h6 : p - 1 + 1 - 1 = p - 1 := by omega
  rw [h6] at key
  omega

open Classical in
theorem linear_set_works {K : Type*} [Field K] [Fintype K] {e : ℕ}
    {S : Finset (Submodule K (Fin (2*e) → K))}
    (p : ℕ) (hp : p.Prime) [CharP K p] (hS : Spread S) (N : ℕ)
    (U : AddSubgroup ((Fin (2*e) → K) × K))
    (hL1 : ∀ (D : Direction S) (a : Fin (2*e) → K), ∃ x ∈ U, x ≠ 0 ∧ x.1 - x.2 • a ∈ D.val)
    (hL2 : ∀ (D : Direction S) (a : Fin (2*e) → K),
      (Finset.univ.filter (fun x => x ∈ U ∧ x ∈ {y : (Fin (2*e) → K) × K | y.1 - y.2 • a ∈ D.val})).card
        ≤ N * (p - 1) + 1)
    (hI1 : ∃ x ∈ U, x ≠ 0 ∧ x.2 = 0)
    (hI2 : (Finset.univ.filter (fun x => x ∈ U ∧ x ∈ {y : (Fin (2*e) → K) × K | y.2 = 0})).card
        ≤ N * (p - 1) + 1) :
    ∃ B : Set (Point S), (∀ D : Direction S, ∀ a : Fin (2*e) → K,
      1 ≤ Set.ncard (B ∩ projectiveLine D a) ∧
      Set.ncard (B ∩ projectiveLine D a) ≤ N) ∧
      1 ≤ Set.ncard (B ∩ infinity S) ∧ Set.ncard (B ∩ infinity S) ≤ N := by
  have hp2 := hp.two_le
  refine ⟨{P | ∃ x ∈ U, x ≠ 0 ∧ x ∈ ptSub P}, ?_, ?_, ?_⟩
  · intro D a
    constructor
    · obtain ⟨x, hxU, hx0, hxD⟩ := hL1 D a
      obtain ⟨P, hP, hxP⟩ := ptSub_cover D a x hxD
      exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem (a := P) ⟨⟨x, hxU, hx0, hxP⟩, hP⟩)
    · rw [Set.ncard_eq_toFinset_card']
      have := count_le p hp hS U {y : (Fin (2*e) → K) × K | y.1 - y.2 • a ∈ D.val}
        (by show (0 : Fin (2*e) → K) - (0 : K) • a ∈ D.val; simp)
        ({P : Point S | ∃ x ∈ U, x ≠ 0 ∧ x ∈ ptSub P} ∩ projectiveLine D a).toFinset (fun P hP => by simp only [Set.mem_toFinset] at hP; exact hP.1)
        (fun P hP => by
          simp only [Set.mem_toFinset] at hP
          intro x hx; exact ptSub_sub D a P hP.2 x hx)
      have h2 := hL2 D a
      exact Nat.le_of_mul_le_mul_right (c := p - 1) (by omega) (by omega)
  · obtain ⟨x, hxU, hx0, hx2⟩ := hI1
    have hx1 : x.1 ≠ 0 := by intro h; exact hx0 (Prod.ext h hx2)
    obtain ⟨D, ⟨hDS, hxD⟩, _⟩ := hS.2 x.1 hx1
    exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem (a := .inr ⟨D, hDS⟩)
      ⟨⟨x, hxU, hx0, hxD, hx2⟩, ⟨_, rfl⟩⟩)
  · rw [Set.ncard_eq_toFinset_card']
    have := count_le p hp hS U {y : (Fin (2*e) → K) × K | y.2 = 0}
      (by show (0 : K) = 0; rfl)
      ({P : Point S | ∃ x ∈ U, x ≠ 0 ∧ x ∈ ptSub P} ∩ infinity S).toFinset (fun P hP => by simp only [Set.mem_toFinset] at hP; exact hP.1)
      (fun P hP => by
        simp only [Set.mem_toFinset] at hP
        obtain ⟨_, ⟨E, rfl⟩⟩ := hP
        intro x hx; exact hx.2)
    exact Nat.le_of_mul_le_mul_right (c := p - 1) (by omega) (by omega)

theorem charP_of_card {K : Type*} [Field K] [Fintype K] (p d : ℕ) (hp : p.Prime)
    (hcard : Fintype.card K = p^d) : CharP K p := by
  obtain ⟨n, hn, hc⟩ := FiniteField.card K (ringChar K)
  have : ringChar K = p := by
    rw [hcard] at hc
    have h1 : ringChar K ∣ p ^ d := by
      rw [hc]; exact dvd_pow_self _ n.ne_zero
    exact (Nat.prime_dvd_prime_iff_eq hn hp).mp (hn.dvd_of_dvd_pow h1)
  rw [← this]; exact ringChar.charP K

open Polynomial Classical in
theorem addpoly_roots_le {K : Type*} [Field K] [Fintype K] (p : ℕ) (hp : p.Prime) (α β γ c : K)
    (h : ¬ (α = 0 ∧ β = 0 ∧ γ = 0)) :
    (Finset.univ.filter (fun x : K => α * x + β * x ^ p + γ * x ^ (p^2) = c)).card ≤ p ^ 2 := by
  set P : K[X] := C α * X + C β * X ^ p + C γ * X ^ (p^2) - C c
  have hp1 : 1 < p := hp.one_lt
  have hpp : p < p ^ 2 := by nlinarith
  have hP0 : P ≠ 0 := by
    intro h0
    apply h
    have h1 := congrArg (fun q => q.coeff 1) h0
    have h2 := congrArg (fun q => q.coeff p) h0
    have h3 := congrArg (fun q => q.coeff (p^2)) h0
    have a1 : (1:ℕ) ≠ p := by omega
    have a2 : (1:ℕ) ≠ p^2 := by omega
    have a3 : p ≠ p^2 := by omega
    simp [P, coeff_X, coeff_C, coeff_X_pow, a1, a2, a3, a3.symm, hp.ne_zero] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hdeg : P.natDegree ≤ p ^ 2 := by
    simp only [P]
    have b1 : 1 ≤ p ^ 2 := by omega
    compute_degree
    all_goals omega
  calc _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Multiset.mem_toFinset, mem_roots hP0]
        simp [P, hx]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ p ^ 2 := hdeg

theorem addHom_ker_ne {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (h : Fintype.card H < Fintype.card G) : ∃ x : G, x ≠ 0 ∧ f x = 0 := by
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f h
  exact ⟨x - y, sub_ne_zero.mpr hxy, by rw [map_sub, hf, sub_self]⟩

theorem exists_functional_e1 {K : Type*} [Field K] [Fintype K] (e : ℕ) (he1 : e = 1)
    (D : Submodule K (Fin (2*e) → K)) (hD : Module.finrank K D = e) :
    ∃ f : (Fin (2*e) → K) →ₗ[K] K, f ≠ 0 ∧ ∀ z, f z = 0 ↔ z ∈ D := by
  subst he1
  have hlt : D < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro h
    have := congrArg (fun M : Submodule K (Fin (2*1) → K) => Module.finrank K M) h
    simp only [finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨f, hf0, hfD⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  refine ⟨f, hf0, ?_⟩
  have hle : D ≤ LinearMap.ker f := by
    intro z hz
    have : f z ∈ Submodule.map f D := Submodule.mem_map_of_mem hz
    rw [hfD] at this
    simpa using this
  have hrange : LinearMap.range f = ⊤ := Module.Dual.range_eq_top_of_ne_zero hf0
  have hker : Module.finrank K (LinearMap.ker f) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this
    omega
  have heq : D = LinearMap.ker f := Submodule.eq_of_le_of_finrank_eq hle (by rw [hD, hker])
  intro z
  rw [heq, LinearMap.mem_ker]

open Classical in
/- e = 1 case, explicit linear set U = {((x + c, x^p), x^(p^2))}. -/
theorem case_e1 {K : Type*} [Field K] [Fintype K] (p d e : ℕ) (hp : p.Prime) [CharP K p]
    (hcard : Fintype.card K = p^d) (he1 : e = 1)
    (S : Finset (Submodule K (Fin (2*e) → K))) (hS : Spread S) (N : ℕ) (hN : p ^ 3 ≤ N * (p - 1) + 1) :
    ∃ B : Set (Point S), (∀ D : Direction S, ∀ a : Fin (2*e) → K,
      1 ≤ Set.ncard (B ∩ projectiveLine D a) ∧
      Set.ncard (B ∩ projectiveLine D a) ≤ N) ∧
      1 ≤ Set.ncard (B ∩ infinity S) ∧ Set.ncard (B ∩ infinity S) ≤ N := by
  have := Fact.mk hp
  let ψ : K × ZMod p →+ (Fin (2*e) → K) × K :=
    { toFun := fun q => (fun i => if i.val = 0 then q.1 + ZMod.castHom (dvd_refl p) K q.2 else q.1 ^ p, q.1 ^ (p^2))
      map_zero' := by
        ext i <;> simp [hp.ne_zero]
      map_add' := by
        intro x y
        ext i
        · simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
          split_ifs
          · ring
          · exact add_pow_char x.1 y.1 p
        · simp only [Prod.fst_add]
          exact add_pow_char_pow x.1 y.1 p 2 }
  have hψ : ∀ q, ψ q = (fun i => if i.val = 0 then q.1 + ZMod.castHom (dvd_refl p) K q.2 else q.1 ^ p, q.1 ^ (p^2)) :=
    fun q => rfl
  have hψinj : ∀ q, ψ q = 0 → q = 0 := by
    rintro ⟨y, c⟩ h0
    have h2 := congrArg Prod.snd h0
    rw [hψ] at h2
    have hy : y = 0 := pow_eq_zero_iff (pow_ne_zero 2 hp.ne_zero) |>.mp h2
    subst hy
    have h1 := congrArg (fun z => z.1 ⟨0, by omega⟩) h0
    simp only [hψ, if_pos, zero_add] at h1
    have hc : c = 0 := (ZMod.castHom (dvd_refl p) K).injective (by simpa using h1)
    rw [hc]; rfl
  apply linear_set_works p hp hS N ψ.range
  · intro D a
    obtain ⟨f, hf0, hfD⟩ := exists_functional_e1 e he1 D.val (hS.1 D.val D.2)
    let lm : (Fin (2*e) → K) × K →+ (Fin (2*e) → K) :=
      AddMonoidHom.mk' (fun y => y.1 - y.2 • a)
        (by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel)
    let g : K × ZMod p →+ K := (f.toAddMonoidHom.comp lm).comp ψ
    have hc : Fintype.card K < Fintype.card (K × ZMod p) := by
      rw [Fintype.card_prod, ZMod.card, hcard]
      have := hp.one_lt
      have : 0 < p ^ d := by positivity
      nlinarith
    obtain ⟨q, hq0, hgq⟩ := addHom_ker_ne g hc
    exact ⟨ψ q, ⟨q, rfl⟩, fun h => hq0 (hψinj q h), (hfD _).mp hgq⟩
  · intro D a
    obtain ⟨f, hf0, hfD⟩ := exists_functional_e1 e he1 D.val (hS.1 D.val D.2)
    let lm : (Fin (2*e) → K) × K →+ (Fin (2*e) → K) :=
      AddMonoidHom.mk' (fun y => y.1 - y.2 • a)
        (by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel)
    let g : K × ZMod p →+ K := (f.toAddMonoidHom.comp lm).comp ψ
    let u : Fin (2*e) → K := fun i => if i.val = 0 then 1 else 0
    let w : Fin (2*e) → K := fun i => if i.val = 0 then 0 else 1
    have hdec : ∀ z : Fin (2*e) → K, z = z ⟨0, by omega⟩ • u + z ⟨1, by omega⟩ • w := by
      intro z; funext i
      have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
        rcases i with ⟨i, hi⟩; subst he1
        interval_cases i <;> simp
      rcases hi with rfl | rfl <;> simp [u, w]
    have hgval : ∀ y c, g (y, c) = f u * y + f w * y ^ p + (-f a) * y ^ (p^2)
        + f u * ZMod.castHom (dvd_refl p) K c := by
      intro y c
      have : (ψ (y, c)).1 = (y + ZMod.castHom (dvd_refl p) K c) • u + y ^ p • w := by
        funext i; simp only [hψ, u, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      show f ((ψ (y, c)).1 - (ψ (y,c)).2 • a) = _
      rw [this, hψ]
      simp only [map_sub, map_add, map_smul, smul_eq_mul]
      ring
    have hαβ : ¬ (f u = 0 ∧ f w = 0 ∧ -f a = 0) := by
      rintro ⟨h1, h2, -⟩
      apply hf0
      refine LinearMap.ext (fun z => ?_)
      rw [hdec z]
      simp [h1, h2]
    have hsub : Finset.univ.filter (fun x => x ∈ ψ.range ∧
          x ∈ {y : (Fin (2*e) → K) × K | y.1 - y.2 • a ∈ D.val})
        ⊆ (Finset.univ.filter (fun q => g q = 0)).image ψ := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        AddMonoidHom.mem_range] at hx
      obtain ⟨⟨q, rfl⟩, hl⟩ := hx
      refine Finset.mem_image.mpr ⟨q, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hfD _).mpr hl
    have hfib : (Finset.univ.filter (fun q => g q = 0)).card ≤ p ^ 2 * p := by
      refine (Finset.card_le_mul_card_image (f := Prod.snd) _ (p ^ 2) ?_).trans ?_
      · intro c _
        have := addpoly_roots_le p hp (f u) (f w) (-f a) (-(f u * ZMod.castHom (dvd_refl p) K c)) hαβ
        refine le_trans ?_ this
        apply Finset.card_le_card_of_injOn Prod.fst
        · rintro ⟨y, c'⟩ hq
          simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_setOf_eq] at hq
          obtain ⟨hq1, rfl⟩ := hq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
          rw [hgval] at hq1
          linear_combination hq1
        · rintro ⟨y, c1⟩ hq ⟨y', c2⟩ hq' hyy
          simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_setOf_eq] at hq hq'
          simp only at hyy
          rw [hyy, hq.2, hq'.2]
      · gcongr
        exact (Finset.card_le_univ _).trans (ZMod.card p).le
    have h1 := Finset.card_le_card hsub
    have h2 := (Finset.card_image_le (s := Finset.univ.filter (fun q => g q = 0)) (f := ψ)).trans hfib
    refine le_trans ?_ hN
    have h3 : p ^ 2 * p = p ^ 3 := by ring
    rw [h3] at h2
    convert h1.trans h2 using 2
    ext x; simp
  · refine ⟨ψ (0, 1), ⟨_, rfl⟩, ?_, ?_⟩
    · intro h0
      have := congrArg (fun y => y.1 ⟨0, by omega⟩) h0
      simp [hψ] at this
    · simp [hψ, hp.ne_zero]
  · have hsub : Finset.univ.filter (fun x => x ∈ ψ.range ∧ x ∈ {y : (Fin (2*e) → K) × K | y.2 = 0})
        ⊆ Finset.univ.image (fun c : ZMod p => ψ (0, c)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        AddMonoidHom.mem_range] at hx
      obtain ⟨⟨⟨y, c⟩, rfl⟩, h2⟩ := hx
      rw [hψ] at h2
      have hy : y = 0 := pow_eq_zero_iff (pow_ne_zero 2 hp.ne_zero) |>.mp h2
      subst hy
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ.image (fun c : ZMod p => ψ (0, c))).card ≤ p := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, ZMod.card p]
    have h3 : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num) p
    refine le_trans ?_ hN
    convert h1.trans (h2.trans h3) using 2
    ext x; simp

open Classical in
/- e ≥ 2 reduction (see NOTES): B = {inl v | ∃ t ∈ T, t ≠ 0, t•v ∈ X} ∪ {inr D0}. -/
theorem xt_works {K : Type*} [Field K] [Fintype K] {e : ℕ}
    {S : Finset (Submodule K (Fin (2*e) → K))}
    (p : ℕ) (hp : p.Prime) [CharP K p] (D0 : Direction S) (N : ℕ) (hN : 2 ≤ N)
    (X : AddSubgroup (Fin (2*e) → K)) (T : AddSubgroup K)
    (hcov : ∀ (D : Direction S) (a : Fin (2*e) → K),
      ∃ x ∈ X, ∃ t ∈ T, t ≠ 0 ∧ x - t • a ∈ D.val)
    (hcount : ∀ (D : Direction S) (a : Fin (2*e) → K),
      (Finset.univ.filter (fun q : (Fin (2*e) → K) × K =>
        q.1 ∈ X ∧ q.2 ∈ T ∧ q.2 ≠ 0 ∧ q.1 - q.2 • a ∈ D.val)).card ≤ (N - 1) * (p - 1)) :
    ∃ B : Set (Point S), (∀ D : Direction S, ∀ a : Fin (2*e) → K,
      1 ≤ Set.ncard (B ∩ projectiveLine D a) ∧
      Set.ncard (B ∩ projectiveLine D a) ≤ N) ∧
      1 ≤ Set.ncard (B ∩ infinity S) ∧ Set.ncard (B ∩ infinity S) ≤ N := by
  set A : Set (Fin (2*e) → K) := {v | ∃ t ∈ T, t ≠ 0 ∧ t • v ∈ X} with hA
  refine ⟨Sum.inl '' A ∪ {Sum.inr D0}, ?_, ?_⟩
  · intro D a
    constructor
    · obtain ⟨x, hx, t, ht, ht0, hxD⟩ := hcov D a
      apply Nat.one_le_iff_ne_zero.mpr
      apply Set.ncard_ne_zero_of_mem (a := Sum.inl (t⁻¹ • x))
      refine ⟨Or.inl ⟨_, ⟨t, ht, ht0, ?_⟩, rfl⟩, ?_⟩
      · rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]; exact hx
      · show t⁻¹ • x - a ∈ D.val
        have : t⁻¹ • x - a = t⁻¹ • (x - t • a) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul]
        rw [this]; exact D.val.smul_mem _ hxD
    · have hsub : (Sum.inl '' A ∪ {Sum.inr D0}) ∩ projectiveLine D a ⊆
          Sum.inl '' (A ∩ {v | v - a ∈ D.val}) ∪ {Sum.inr D0} := by
        rintro P ⟨hP1 | hP1, hP2⟩
        · obtain ⟨v, hv, rfl⟩ := hP1
          exact Or.inl ⟨v, ⟨hv, hP2⟩, rfl⟩
        · exact Or.inr hP1
      have hAL : Set.ncard (A ∩ {v | v - a ∈ D.val}) ≤ N - 1 := by
        have hp2 := hp.two_le
        have hch : ∀ v : Fin (2*e) → K, ∃ t : K, v ∈ A → (t ∈ T ∧ t ≠ 0 ∧ t • v ∈ X) := by
          intro v
          by_cases h : v ∈ A
          · obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, fun _ => ⟨h1, h2, h3⟩⟩
          · exact ⟨0, fun h' => absurd h' h⟩
        choose τ hτ using hch
        have hcast : ∀ j : ℕ, 1 ≤ j → j ≤ p - 1 → (j : K) ≠ 0 := by
          intro j h1 h2 hj
          rw [CharP.cast_eq_zero_iff K p] at hj
          have := Nat.le_of_dvd (by omega) hj
          omega
        rw [Set.ncard_eq_toFinset_card']
        have key : ((A ∩ {v | v - a ∈ D.val}).toFinset ×ˢ Finset.Icc 1 (p-1)).card ≤
            (Finset.univ.filter (fun q : (Fin (2*e) → K) × K =>
              q.1 ∈ X ∧ q.2 ∈ T ∧ q.2 ≠ 0 ∧ q.1 - q.2 • a ∈ D.val)).card := by
          apply Finset.card_le_card_of_injOn
            (fun q => (((q.2 : K) * τ q.1) • q.1, (q.2 : K) * τ q.1))
          · rintro ⟨v, j⟩ hq
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
              Set.mem_toFinset] at hq
            obtain ⟨⟨hvA, hvL⟩, hj1, hj2⟩ := hq
            obtain ⟨h1, h2, h3⟩ := hτ v hvA
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
            refine ⟨?_, ?_, mul_ne_zero (hcast j hj1 hj2) h2, ?_⟩
            · rw [← smul_smul, Nat.cast_smul_eq_nsmul]; exact X.nsmul_mem h3 j
            · rw [← smul_eq_mul, Nat.cast_smul_eq_nsmul]; exact T.nsmul_mem h1 j
            · rw [← smul_sub]; exact D.val.smul_mem _ hvL
          · rintro ⟨v, j⟩ hq ⟨v', j'⟩ hq' hg
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
              Set.mem_toFinset] at hq hq'
            simp only [Prod.mk.injEq] at hg
            obtain ⟨hg1, hg2⟩ := hg
            have hne : (j : K) * τ v ≠ 0 := mul_ne_zero (hcast j hq.2.1 hq.2.2) (hτ v hq.1.1).2.1
            have hvv : v = v' := by
              rw [← hg2] at hg1
              have := congrArg (fun y => ((j : K) * τ v)⁻¹ • y) hg1
              simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
              exact this
            subst hvv
            have hj : (j : K) = (j' : K) :=
              mul_right_cancel₀ (hτ v hq.1.1).2.1 hg2
            rw [CharP.natCast_eq_natCast K p] at hj
            have : j = j' := by
              unfold Nat.ModEq at hj
              rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hj
            rw [this]
        rw [Finset.card_product, Nat.card_Icc] at key
        have h6 : p - 1 + 1 - 1 = p - 1 := by omega
        rw [h6] at key
        exact Nat.le_of_mul_le_mul_right (key.trans (hcount D a)) (by omega)
      calc _ ≤ Set.ncard (Sum.inl '' (A ∩ {v | v - a ∈ D.val}) ∪ {Sum.inr D0}) :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Set.ncard (Sum.inl '' (A ∩ {v | v - a ∈ D.val})) + Set.ncard {(Sum.inr D0 : Point S)} :=
            Set.ncard_union_le _ _
        _ ≤ N := by
            rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_singleton]
            omega
  · have : (Sum.inl '' A ∪ {Sum.inr D0}) ∩ infinity S = {Sum.inr D0} := by
      ext P
      rcases P with v | E
      · simp [infinity]
      · simp [infinity]
    rw [this, Set.ncard_singleton]
    omega

open Classical in
theorem pair_count {K : Type*} [Field K] [Fintype K] {e : ℕ}
    (X : AddSubgroup (Fin (2*e) → K)) (T : AddSubgroup K) (D : Submodule K (Fin (2*e) → K))
    (a : Fin (2*e) → K) (r s : ℕ)
    (hX : (Finset.univ.filter (fun x => x ∈ X ∧ x ∈ D)).card ≤ s)
    (hT : (Finset.univ.filter (fun t => t ∈ T)).card ≤ r + 1) :
    (Finset.univ.filter (fun q : (Fin (2*e) → K) × K =>
        q.1 ∈ X ∧ q.2 ∈ T ∧ q.2 ≠ 0 ∧ q.1 - q.2 • a ∈ D)).card ≤ r * s := by
  rw [Nat.mul_comm r s]
  refine (Finset.card_le_mul_card_image (f := Prod.snd) _ s ?_).trans ?_
  · intro t _
    by_cases hne : ∃ x0, x0 ∈ X ∧ x0 - t • a ∈ D
    · obtain ⟨x0, hx0X, hx0D⟩ := hne
      refine le_trans ?_ hX
      apply Finset.card_le_card_of_injOn (fun q => q.1 - x0)
      · rintro ⟨x, t'⟩ hq
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hq ⊢
        obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := hq
        refine ⟨X.sub_mem h1 hx0X, ?_⟩
        have := D.sub_mem h4 hx0D
        convert this using 1; abel
      · rintro ⟨x, t1⟩ hq ⟨x', t2⟩ hq' hg
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hq hq'
        simp only [sub_left_inj] at hg
        rw [hg, hq.2, hq'.2]
    · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨x, t'⟩ hq heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only at heq
      subst heq
      exact hne ⟨x, hq.1, hq.2.2.2⟩
  · gcongr
    have : (Finset.univ.filter (fun q : (Fin (2*e) → K) × K =>
        q.1 ∈ X ∧ q.2 ∈ T ∧ q.2 ≠ 0 ∧ q.1 - q.2 • a ∈ D)).image Prod.snd ⊆
        (Finset.univ.filter (fun t => t ∈ T)).erase 0 := by
      intro t ht
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨⟨x, t'⟩, ⟨_, h2, h3, _⟩, rfl⟩ := ht
      simp [h2, h3]
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_erase_of_mem (by simp [T.zero_mem])]
    omega

open Classical in
/- covering via counting: kernel of (x,t) ↦ [x - t•a] ∈ V⧸D has ≥ |X||T|/|V⧸D| elements,
   only |X∩D| of them have t = 0. -/
theorem cov_count {K : Type*} [Field K] [Fintype K] {e : ℕ}
    (X : AddSubgroup (Fin (2*e) → K)) (T : AddSubgroup K) (D : Submodule K (Fin (2*e) → K))
    (a : Fin (2*e) → K)
    (h : (Finset.univ.filter (fun x => x ∈ X ∧ x ∈ D)).card * Fintype.card K ^ (2*e) <
      (Finset.univ.filter (fun x => x ∈ X)).card * (Finset.univ.filter (fun t => t ∈ T)).card
        * (Finset.univ.filter (fun x : Fin (2*e) → K => x ∈ D)).card) :
    ∃ x ∈ X, ∃ t ∈ T, t ≠ 0 ∧ x - t • a ∈ D := by
  by_contra hne
  push_neg at hne
  let g : (Fin (2*e) → K) × K → (Fin (2*e) → K) ⧸ D :=
    fun q => Submodule.Quotient.mk (q.1 - q.2 • a)
  have h1 := Finset.card_le_mul_card_image (f := g)
    ((Finset.univ.filter (fun x => x ∈ X)) ×ˢ (Finset.univ.filter (fun t => t ∈ T)))
    (Finset.univ.filter (fun x => x ∈ X ∧ x ∈ D)).card (by
      intro y _
      by_cases hq : ∃ q0, q0.1 ∈ X ∧ q0.2 ∈ T ∧ g q0 = y
      · obtain ⟨q0, hq01, hq02, hq0y⟩ := hq
        apply Finset.card_le_card_of_injOn (fun q => q.1 - q0.1)
        · rintro ⟨x, t⟩ hq
          simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, Set.mem_setOf_eq] at hq ⊢
          obtain ⟨⟨hx, ht⟩, hgy⟩ := hq
          rw [← hq0y] at hgy
          have hD : (x - q0.1) - (t - q0.2) • a ∈ D := by
            have := (Submodule.Quotient.eq D).mp hgy
            convert this using 1; simp only [sub_smul]; abel
          by_cases htt : t = q0.2
          · refine ⟨X.sub_mem hx hq01, ?_⟩
            simpa [htt] using hD
          · exact absurd hD (hne _ (X.sub_mem hx hq01) _ (T.sub_mem ht hq02) (sub_ne_zero.mpr htt))
        · have ht2 : ∀ x t, x ∈ X → t ∈ T → g (x, t) = y → t = q0.2 := by
            intro x t hx ht hgy
            rw [← hq0y] at hgy
            by_contra htt
            apply hne _ (X.sub_mem hx hq01) _ (T.sub_mem ht hq02) (sub_ne_zero.mpr htt)
            have := (Submodule.Quotient.eq D).mp hgy
            convert this using 1; simp only [sub_smul]; abel
          rintro ⟨x, t⟩ hq ⟨x', t'⟩ hq' hg
          simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, Set.mem_setOf_eq] at hq hq'
          simp only [sub_left_inj] at hg
          rw [hg, ht2 x t hq.1.1 hq.1.2 hq.2, ht2 x' t' hq'.1.1 hq'.1.2 hq'.2]
      · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨x, t⟩ hxt hgy
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hxt
        exact hq ⟨(x, t), hxt.1, hxt.2, hgy⟩)
  rw [Finset.card_product] at h1
  have h2 : (((Finset.univ.filter (fun x => x ∈ X)) ×ˢ
      (Finset.univ.filter (fun t => t ∈ T))).image g).card ≤ Nat.card ((Fin (2*e) → K) ⧸ D) := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  have h3 := Submodule.card_eq_card_quotient_mul_card D
  have h4 : Nat.card D = (Finset.univ.filter (fun x : Fin (2*e) → K => x ∈ D)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h5 : Nat.card (Fin (2*e) → K) = Fintype.card K ^ (2*e) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  rw [h4, h5] at h3
  have h6 := Nat.mul_le_mul_right (Finset.univ.filter (fun x : Fin (2*e) → K => x ∈ D)).card
    (h1.trans (Nat.mul_le_mul_left _ h2))
  rw [h3] at h
  nlinarith

open Classical in
theorem exists_T {K : Type*} [Field K] [Fintype K] (p d k : ℕ) (hp : p.Prime)
    (hcard : Fintype.card K = p^d)
    (hk : k ≤ d) : ∃ T : AddSubgroup K, (Finset.univ.filter (fun t => t ∈ T)).card = p ^ k := by
  have := Fact.mk hp
  have hdvd : p ^ k ∣ Nat.card (Multiplicative K) := by
    rw [show Nat.card (Multiplicative K) = Nat.card K from rfl, Nat.card_eq_fintype_card, hcard]
    exact Nat.pow_dvd_pow p hk
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
  refine ⟨Subgroup.toAddSubgroup' H, ?_⟩
  rw [← hH, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rfl

open Polynomial Classical in
theorem fixp_card {K : Type*} [Field K] [Fintype K] (p : ℕ) (hp : p.Prime) :
    (Finset.univ.filter (fun k : K => k ^ p = k)).card ≤ p := by
  set P : K[X] := X ^ p - X
  have hp1 : 1 < p := hp.one_lt
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff p) h0
    have a1 : (1:ℕ) ≠ p := by omega
    simp [P, coeff_X, a1] at h1
  have hdeg : P.natDegree ≤ p := by
    simp only [P]
    compute_degree
    all_goals omega
  calc _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Multiset.mem_toFinset, mem_roots hP0]
        simp [P, hx]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ p := hdeg

open Classical in
theorem frob_count {K : Type*} [Field K] [Fintype K] (p e : ℕ) (hp : p.Prime) [CharP K p]
    {V : Type*} [AddCommGroup V] [Module K V]
    (L1 L2 : (Fin e → K) →ₗ[K] V) (D : Submodule K V) (hL1 : ∀ z, L1 z ∈ D → z = 0) :
    (Finset.univ.filter (fun x : Fin e → K => L1 (fun i => x i ^ p) + L2 x ∈ D)).card ≤ p ^ e := by
  have := Fact.mk hp
  set σ : (Fin e → K) → (Fin e → K) := fun x i => x i ^ p with hσ
  have σadd : ∀ x y, σ (x + y) = σ x + σ y := fun x y => funext fun i => by
    simp only [σ, Pi.add_apply]; exact add_pow_char _ _ p
  have σsmul : ∀ (c : K) x, σ (c • x) = c ^ p • σ x := fun c x => funext fun i => by
    simp [σ, mul_pow]
  have σsum : ∀ {ι : Type _} (s : Finset ι) (c : ι → K) (v : ι → Fin e → K),
      σ (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i ^ p • σ (v i) := by
    intro ι s c v
    induction s using Finset.induction_on with
    | empty => funext i; simp [σ, hp.ne_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, σadd, σsmul, ih]
  have σinj : ∀ x, σ x = 0 → x = 0 := fun x h => funext fun i => by
    have := congrFun h i
    simpa [σ, hp.ne_zero] using this
  have frob_surj : ∀ a : K, ∃ g : K, g ^ p = a := by
    have : Function.Injective (fun g : K => g ^ p) := frobenius_inj K p
    exact Finite.injective_iff_surjective.mp this
  set Ys : Set (Fin e → K) := {x | L1 (σ x) + L2 x ∈ D} with hYs
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K Ys
  haveI : Fintype b := Fintype.ofFinite b
  have hcardb : Fintype.card b ≤ e := by
    have := hli.fintype_card_le_finrank; simpa using this
  have hmem : ∀ y ∈ Ys, ∃ c : b → K, ∑ i, c i • (i : Fin e → K) = y := by
    intro y hy
    have : y ∈ Submodule.span K (Set.range ((↑) : b → Fin e → K)) := by
      rw [Subtype.range_coe, hspan]; exact Submodule.subset_span hy
    exact (Submodule.mem_span_range_iff_exists_fun K).mp this
  have hfix : ∀ y ∈ Ys, ∀ c : b → K, ∑ i, c i • (i : Fin e → K) = y → ∀ i, c i ^ p = c i := by
    intro y hy c hc
    have h1 : ∀ i : b, L1 (σ i) + L2 i ∈ D := fun i => hbs i.2
    have h2 : ∑ i, c i • (L1 (σ i) + L2 i) ∈ D := D.sum_mem fun i _ => D.smul_mem _ (h1 i)
    have h3 := D.sub_mem hy h2
    have h4 : L1 (σ y) + L2 y - ∑ i, c i • (L1 (σ i) + L2 i)
        = L1 (∑ i, (c i ^ p - c i) • σ i) := by
      rw [← hc, σsum]
      simp only [map_sum, map_smul, smul_add, Finset.sum_add_distrib, sub_smul,
        Finset.sum_sub_distrib, map_sub]
      abel
    rw [h4] at h3
    have h5 := hL1 _ h3
    choose g hg using frob_surj
    have h6 : σ (∑ i, g (c i ^ p - c i) • (i : Fin e → K)) = 0 := by
      rw [σsum]; simp only [hg]; exact h5
    have h7 := σinj _ h6
    have h8 := Fintype.linearIndependent_iff.mp hli _ h7
    intro i
    have h9 := hg (c i ^ p - c i)
    rw [h8 i, zero_pow hp.ne_zero] at h9
    exact sub_eq_zero.mp h9.symm
  choose coef hcoef using hmem
  set R := Finset.univ.filter (fun k : K => k ^ p = k)
  calc _ ≤ (Fintype.piFinset (fun _ : b => R)).card := by
        apply Finset.card_le_card_of_injOn (fun y => if h : y ∈ Ys then coef y h else 0)
        · intro y hy
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
          have hy' : y ∈ Ys := hy
          simp only [dif_pos hy', Finset.mem_coe, Fintype.mem_piFinset, R, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact hfix y hy' _ (hcoef y hy')
        · intro y hy y' hy' heq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy hy'
          have h1 : y ∈ Ys := hy
          have h2 : y' ∈ Ys := hy'
          simp only [dif_pos h1, dif_pos h2] at heq
          rw [← hcoef y h1, ← hcoef y' h2, heq]
    _ = R.card ^ Fintype.card b := by simp
    _ ≤ p ^ Fintype.card b := Nat.pow_le_pow_left (fixp_card p hp) _
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos hcardb

open Classical in
/- Frobenius-graph construction (NOTES): X = {x + J(Frob x) : x ∈ D∞}. -/
theorem exists_X {K : Type*} [Field K] [Fintype K] (p d e : ℕ) (hp : p.Prime) [CharP K p]
    (hcard : Fintype.card K = p^d) (he : 1 ≤ e)
    (S : Finset (Submodule K (Fin (2*e) → K))) (hS : Spread S) (hS2 : 2 ≤ S.card) :
    ∃ X : AddSubgroup (Fin (2*e) → K), (Finset.univ.filter (fun x => x ∈ X)).card = p ^ (d*e) ∧
      ∀ D ∈ S, (Finset.univ.filter (fun x => x ∈ X ∧ x ∈ D)).card ≤ p ^ e := by
  have := Fact.mk hp
  obtain ⟨D1, h1, D2, h2, h12⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have hdisj : ∀ D ∈ S, ∀ E ∈ S, D ≠ E → ∀ v, v ∈ D → v ∈ E → v = 0 := by
    intro D hD E hE hDE v hvD hvE
    by_contra hv
    obtain ⟨G, _, hG⟩ := hS.2 v hv
    exact hDE ((hG D ⟨hD, hvD⟩).trans (hG E ⟨hE, hvE⟩).symm)
  let b1 := Module.finBasisOfFinrankEq K D1 (hS.1 D1 h1)
  let b2 := Module.finBasisOfFinrankEq K D2 (hS.1 D2 h2)
  let L1 : (Fin e → K) →ₗ[K] (Fin (2*e) → K) := D1.subtype ∘ₗ b1.equivFun.symm.toLinearMap
  let L2 : (Fin e → K) →ₗ[K] (Fin (2*e) → K) := D2.subtype ∘ₗ b2.equivFun.symm.toLinearMap
  have hL1m : ∀ z, L1 z ∈ D1 := fun z => (b1.equivFun.symm z).2
  have hL2m : ∀ z, L2 z ∈ D2 := fun z => (b2.equivFun.symm z).2
  have hL1i : ∀ z, L1 z = 0 → z = 0 := by
    intro z hz
    have : b1.equivFun.symm z = 0 := Subtype.ext hz
    exact b1.equivFun.symm.injective (by rw [this, map_zero])
  have hL2i : ∀ z, L2 z = 0 → z = 0 := by
    intro z hz
    have : b2.equivFun.symm z = 0 := Subtype.ext hz
    exact b2.equivFun.symm.injective (by rw [this, map_zero])
  let φ : (Fin e → K) →+ (Fin (2*e) → K) :=
    { toFun := fun x => L1 (fun i => x i ^ p) + L2 x
      map_zero' := by
        have : (fun i => (0 : Fin e → K) i ^ p) = 0 := by funext i; simp [hp.ne_zero]
        show L1 (fun i => (0 : Fin e → K) i ^ p) + L2 0 = 0
        rw [this]; simp
      map_add' := by
        intro x y
        have : (fun i => (x + y) i ^ p) = (fun i => x i ^ p) + (fun i => y i ^ p) := by
          funext i; simp only [Pi.add_apply]; exact add_pow_char _ _ p
        simp only [this, map_add]; abel }
  have hφ : ∀ x, φ x = L1 (fun i => x i ^ p) + L2 x := fun x => rfl
  have hφi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hφ] at hx
    have h3 : L2 x = -L1 (fun i => x i ^ p) := eq_neg_of_add_eq_zero_right hx
    have h4 : L2 x = 0 := hdisj D1 h1 D2 h2 h12 _ (by rw [h3]; exact D1.neg_mem (hL1m _)) (hL2m x)
    exact hL2i x h4
  refine ⟨φ.range, ?_, ?_⟩
  · have h5 : (Finset.univ.image φ).card = p ^ (d*e) := by
      rw [Finset.card_image_of_injective _ hφi, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hcard, ← pow_mul]
    rw [← h5]
    congr 1
    ext v; simp
  · intro D hD
    have hsub : Finset.univ.filter (fun x => x ∈ φ.range ∧ x ∈ D) ⊆
        (Finset.univ.filter (fun x : Fin e → K => L1 (fun i => x i ^ p) + L2 x ∈ D)).image φ := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.mem_range] at hv
      obtain ⟨⟨x, rfl⟩, hxD⟩ := hv
      exact Finset.mem_image.mpr ⟨x, by simpa [hφ] using hxD, rfl⟩
    have hB : (Finset.univ.filter (fun x : Fin e → K => L1 (fun i => x i ^ p) + L2 x ∈ D)).card
        ≤ p ^ e := by
      by_cases hD1 : D = D1
      · subst hD1
        have : Finset.univ.filter (fun x : Fin e → K => L1 (fun i => x i ^ p) + L2 x ∈ D) ⊆ {0} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have h5 : L2 x ∈ D := by
            have := D.sub_mem hx (hL1m (fun i => x i ^ p))
            simpa using this
          have := hL2i x (hdisj D hD D2 h2 h12 _ h5 (hL2m x))
          simp [this]
        refine (Finset.card_le_card this).trans ?_
        simp only [Finset.card_singleton]
        exact Nat.one_le_pow _ _ hp.pos
      · apply frob_count p e hp L1 L2 D
        intro z hz
        exact hL1i z (hdisj D hD D1 h1 hD1 _ hz (hL1m z))
    have hfin := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hB)
    refine le_trans (le_of_eq ?_) hfin
    congr 1
    ext v; simp
end

theorem Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound_proof {K : Type*} [Field K] [Fintype K] (p d e : ℕ) (hp : p.Prime)
    (hcard : Fintype.card K=p^d) (hd : 1 ≤ d) (he : 1 ≤ e)
    (S : Finset (Submodule K (Vector K e))) (hS : Spread S) :
    ∃ B : Set (Point S), (∀ D : Direction S, ∀ a : Vector K e,
      1 ≤ Set.ncard (B ∩ projectiveLine D a) ∧
      Set.ncard (B ∩ projectiveLine D a) ≤ bound p d e) ∧
      1 ≤ Set.ncard (B ∩ infinity S) ∧ Set.ncard (B ∩ infinity S) ≤ bound p d e := by
  have hq : 2 ≤ p ^ d := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hqe : 2 ≤ (p ^ d) ^ e := le_trans hq (Nat.le_self_pow (by omega) _)
  have hSc : S.card = p ^ (d * e) + 1 := by
    have h := spread_card_aux e S hS
    generalize S.card = n at h ⊢
    rw [hcard, mul_comm 2 e, pow_mul] at h
    rw [pow_mul]
    have h2 : ((p ^ d) ^ e) ^ 2 - 1 = ((p ^ d) ^ e + 1) * ((p ^ d) ^ e - 1) := by
      rw [← Nat.sq_sub_sq]
    rw [h2] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h
  have hb1 : 1 ≤ bound p d e := by unfold bound; split_ifs <;> omega
  by_cases hsmall : p ^ (d * e) + 1 ≤ bound p d e
  · refine ⟨infinity S, ?_, ?_⟩
    · intro D a
      have : infinity S ∩ projectiveLine D a = {Sum.inr D} := by
        ext x
        rcases x with v | E
        · simp [infinity]
        · simp [infinity, projectiveLine]
      rw [this, Set.ncard_singleton]
      exact ⟨le_rfl, hb1⟩
    · rw [Set.inter_self, infinity, Set.ncard_range_of_injective Sum.inr_injective,
        Nat.card_eq_fintype_card, Fintype.card_coe, hSc]
      exact ⟨by omega, hsmall⟩
  · haveI := charP_of_card p d hp hcard
    by_cases he1 : e = 1
    · have hd2 : 2 ≤ d := by
        by_contra hd2
        apply hsmall
        have : d = 1 := by omega
        subst this; subst he1
        simp [bound]
      have hb : bound p d e = 1 + p * (p + 1) := by
        subst he1
        unfold bound
        rw [if_pos (by omega)]
        have hp1 := hp.one_lt
        have : (p ^ (1 + 1) - 1) = (p + 1) * (p - 1) := by
          rw [show p ^ (1+1) = p * p by ring]
          zify [Nat.one_le_iff_ne_zero.mpr (show p * p ≠ 0 by positivity), hp1.le]
          ring
        rw [pow_one, this, Nat.mul_div_cancel _ (by omega)]
      apply case_e1 p d e hp hcard he1 S hS
      rw [hb]
      have hp1 := hp.one_lt
      zify [hp1.le]
      push_cast
      nlinarith
    · -- general e ≥ 2 construction (see NOTES.md)
      have hde : e + 1 ≤ d := by
        by_contra h
        apply hsmall
        unfold bound
        rw [if_neg h]
        have h1 : d * e ≤ e ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right e (by omega)
        have := Nat.pow_le_pow_right hp.pos h1
        omega
      have hpos := Nat.one_le_pow (d*e) p hp.pos
      obtain ⟨T, hT⟩ := exists_T p d (e+1) hp hcard hde
      obtain ⟨X, hX, hXD⟩ := exists_X p d e hp hcard he S hS (by rw [hSc]; omega)
      have hne : S.Nonempty := by rw [← Finset.card_pos, hSc]; omega
      obtain ⟨D0, hD0⟩ := hne
      have hb : (bound p d e - 1) * (p - 1) = (p^(e+1) - 1) * p^e := by
        unfold bound; rw [if_pos hde]
        have hdvd : (p - 1) ∣ (p^(e+1) - 1) := by simpa using Nat.sub_dvd_pow_sub_pow p 1 (e+1)
        rw [Nat.add_sub_cancel_left, mul_assoc, Nat.div_mul_cancel hdvd, mul_comm]
      have hpe1 : p ≤ p^(e+1) := Nat.le_self_pow (by omega) p
      have hpe : 1 ≤ p^e := Nat.one_le_pow e p hp.pos
      have hp2 := hp.two_le
      have hb2 : 2 ≤ bound p d e := by
        by_contra hlt
        have h0 : bound p d e - 1 = 0 := by omega
        rw [h0, zero_mul] at hb
        have : 1 ≤ (p^(e+1) - 1) * p^e := Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (by omega) (by omega))
        omega
      apply xt_works p hp ⟨D0, hD0⟩ (bound p d e) hb2 X T
      · intro D a
        classical
        apply cov_count X T D.val a
        have hDc : (Finset.univ.filter (fun v : Fin (2*e) → K => v ∈ D.val)).card = p ^ (d*e) := by
          have := Module.natCard_eq_pow_finrank (K := K) (V := D.val)
          rw [hS.1 D.val D.2, Nat.card_eq_fintype_card (α := K), hcard, ← pow_mul] at this
          rw [← this, Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [hDc, hX, hT, hcard, ← pow_mul]
        refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (hXD D.val D.2)) ?_
        rw [← pow_add, ← pow_add, ← pow_add]
        apply Nat.pow_lt_pow_right hp.one_lt
        nlinarith
      · intro D a
        refine (pair_count X T D.val a (p^(e+1)-1) (p^e) (hXD D.val D.2) (by rw [hT]; omega)).trans ?_
        rw [hb]

