/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos413.Defs

/-! Proof of `Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k`, as written by the harness's prover (helper lemmas verbatim). -/

public section

open ArithmeticFunction
open scoped omega Omega
namespace Erdos413

section
lemma e413_pow_len_le (q : ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, q ≤ x) → q ^ l.length ≤ l.prod
  | [], _ => by simp
  | a :: t, h => by
    have ha : q ≤ a := h a (by simp)
    have ht : q ^ t.length ≤ t.prod := e413_pow_len_le q t (fun x hx => h x (by simp [hx]))
    rw [List.length_cons, List.prod_cons, pow_succ]
    calc q ^ t.length * q ≤ t.prod * a := Nat.mul_le_mul ht ha
      _ = a * t.prod := Nat.mul_comm _ _

lemma e413_prod_ne_zero (l : List ℕ) (hp : ∀ p ∈ l, p.Prime) : l.prod ≠ 0 := by
  have := e413_pow_len_le 1 l (fun x hx => (hp x hx).one_lt.le)
  rw [one_pow] at this
  omega

lemma e413_omega_list (l : List ℕ) (m : ℕ) (hp : ∀ p ∈ l, p.Prime) (hm : l.prod = m) :
    ArithmeticFunction.cardFactors m = l.length := by
  rw [ArithmeticFunction.cardFactors_apply]
  exact ((Nat.primeFactorsList_unique hm hp).length_eq).symm

lemma e413_pow_omega_le (c q : ℕ) (hc : c ≠ 0) (h : ∀ p, p.Prime → p ∣ c → q ≤ p) :
    q ^ ArithmeticFunction.cardFactors c ≤ c := by
  rw [ArithmeticFunction.cardFactors_apply]
  calc q ^ c.primeFactorsList.length ≤ c.primeFactorsList.prod :=
        e413_pow_len_le q _ (fun x hx => h x (Nat.prime_of_mem_primeFactorsList hx)
          (Nat.dvd_of_mem_primeFactorsList hx))
    _ = c := Nat.prod_primeFactorsList hc

lemma e413_small (c q : ℕ) (h : ∀ p, 2 ≤ p → p < q → ¬ p ∣ c) :
    ∀ p, p.Prime → p ∣ c → q ≤ p := by
  intro p hp hd
  by_contra hcon
  exact h p hp.two_le (by omega) hd

lemma e413_upper (l : List ℕ) (c m q k B : ℕ) (hp : ∀ p ∈ l, p.Prime) (hm : l.prod * c = m)
    (hc : c ≠ 0) (hq : 0 < q) (hqc : ∀ p, p.Prime → p ∣ c → q ≤ p) (hk : c < q ^ k)
    (hB : l.length + k ≤ B) :
    ArithmeticFunction.cardFactors m < B := by
  subst hm
  rw [ArithmeticFunction.cardFactors_mul (e413_prod_ne_zero l hp) hc,
    e413_omega_list l _ hp rfl]
  have h1 := e413_pow_omega_le c q hc hqc
  have : ArithmeticFunction.cardFactors c < k := by
    by_contra hcon
    have h2 := Nat.pow_le_pow_right hq (not_lt.mp hcon)
    exact absurd hk (not_lt.mpr (le_trans h2 h1))
  omega

lemma e413_low (l : List ℕ) (c m L : ℕ) (hp : ∀ p ∈ l, p.Prime) (hm : l.prod * c = m)
    (hc : 2 ≤ c) (hL : L ≤ l.length + 1) : L ≤ ArithmeticFunction.cardFactors m := by
  subst hm
  have hc0 : c ≠ 0 := by omega
  rw [ArithmeticFunction.cardFactors_mul (e413_prod_ne_zero l hp) hc0,
    e413_omega_list l _ hp rfl]
  have : 0 < ArithmeticFunction.cardFactors c := by
    rw [ArithmeticFunction.cardFactors_apply]
    rcases h : c.primeFactorsList with _ | ⟨a, t⟩
    · have hpr := Nat.prod_primeFactorsList hc0
      rw [h, List.prod_nil] at hpr
      omega
    · simp
  omega
end

/-- Selfridge computed that the largest `Ω`-barrier below `10^5` is `99840`. -/
theorem erdos_413.variants.bigOmega_largest_barrier_lt_100k_proof :
    IsGreatest {n : ℕ | n < 10 ^ 5 ∧ IsBarrier (fun m => Ω m) n} 99840 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · intro m hm
    have key : m + ArithmeticFunction.cardFactors m ≤ 99840 := by
      rcases Nat.lt_or_ge m 99825 with h | h
      · rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp
        · have h1 := e413_pow_omega_le m 2 (by omega) (fun p hp _ => hp.two_le)
          have h2 : ArithmeticFunction.cardFactors m < 17 := by
            by_contra hcon
            have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hcon)
            have h4 : m < 2 ^ 17 := lt_of_lt_of_le h (by norm_num)
            exact absurd (lt_of_le_of_lt (le_trans h3 h1) h4) (lt_irrefl _)
          omega
      · have f25 : ArithmeticFunction.cardFactors 99825 < 16 :=
          e413_upper [] 99825 99825 3 11 16 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 99825 3 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f26 : ArithmeticFunction.cardFactors 99826 < 15 :=
          e413_upper [2] 49913 99826 3 10 15 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 49913 3 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f27 : ArithmeticFunction.cardFactors 99827 < 14 :=
          e413_upper [] 99827 99827 3 11 14 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 99827 3 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f28 : ArithmeticFunction.cardFactors 99828 < 13 :=
          e413_upper [2, 2] 24957 99828 3 10 13 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 24957 3 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f29 : ArithmeticFunction.cardFactors 99829 < 12 :=
          e413_upper [] 99829 99829 3 11 12 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 99829 3 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f30 : ArithmeticFunction.cardFactors 99830 < 11 :=
          e413_upper [2] 49915 99830 3 10 11 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 49915 3 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f31 : ArithmeticFunction.cardFactors 99831 < 10 :=
          e413_upper [3] 33277 99831 5 7 10 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 33277 5 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f32 : ArithmeticFunction.cardFactors 99832 < 9 :=
          e413_upper [2, 2, 2] 12479 99832 7 5 9 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 12479 7 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f33 : ArithmeticFunction.cardFactors 99833 < 8 :=
          e413_upper [] 99833 99833 5 8 8 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 99833 5 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f34 : ArithmeticFunction.cardFactors 99834 < 7 :=
          e413_upper [2, 3, 7] 2377 99834 7 4 7 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 2377 7 (by intro p h1 h2; interval_cases p <;> omega))
            (by norm_num) (by norm_num)
        have f35 : ArithmeticFunction.cardFactors 99835 < 6 :=
          e413_upper [5, 41, 487] 1 99835 2 1 6 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 1 2 (by intro p h1 h2; omega))
            (by norm_num) (by norm_num)
        have f36 : ArithmeticFunction.cardFactors 99836 < 5 :=
          e413_upper [2, 2, 11, 2269] 1 99836 2 1 5 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 1 2 (by intro p h1 h2; omega))
            (by norm_num) (by norm_num)
        have f37 : ArithmeticFunction.cardFactors 99837 < 4 :=
          e413_upper [3, 3, 11093] 1 99837 2 1 4 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 1 2 (by intro p h1 h2; omega))
            (by norm_num) (by norm_num)
        have f38 : ArithmeticFunction.cardFactors 99838 < 3 :=
          e413_upper [2, 49919] 1 99838 2 1 3 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 1 2 (by intro p h1 h2; omega))
            (by norm_num) (by norm_num)
        have f39 : ArithmeticFunction.cardFactors 99839 < 2 :=
          e413_upper [99839] 1 99839 2 1 2 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (e413_small 1 2 (by intro p h1 h2; omega))
            (by norm_num) (by norm_num)
        interval_cases m <;> omega
    show (m : ℝ) + ((ArithmeticFunction.cardFactors m : ℕ) : ℝ) ≤ ((99840 : ℕ) : ℝ)
    exact_mod_cast key
  · intro n hn
    obtain ⟨hn1, hb⟩ := hn
    have hn2 : n < 100000 := lt_of_lt_of_le hn1 (by norm_num)
    have hb' : ∀ m, m < n → m + ArithmeticFunction.cardFactors m ≤ n := by
      intro m hm
      have h := hb m hm
      have h' : (m : ℝ) + ((ArithmeticFunction.cardFactors m : ℕ) : ℝ) ≤ (n : ℝ) := h
      exact_mod_cast h'
    have key : ∀ m L : ℕ, m < n → L ≤ ArithmeticFunction.cardFactors m → n < m + L → False := by
      intro m L h1 h2 h3
      have := hb' m h1
      omega
    by_contra hc
    by_cases c1 : n ≤ 99851
    · exact key 99840 12 (by omega) (e413_low [2,2,2,2,2,2,2,2,2,3,5] 13 99840 12
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c2 : n ≤ 99852
    · exact key 99848 5 (by omega) (e413_low [2,2,2,7] 1783 99848 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c3 : n ≤ 99856
    · exact key 99852 5 (by omega) (e413_low [2,2,3,53] 157 99852 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c4 : n ≤ 99861
    · exact key 99856 6 (by omega) (e413_low [2,2,2,2,79] 79 99856 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c5 : n ≤ 99862
    · exact key 99858 5 (by omega) (e413_low [2,3,11,17] 89 99858 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c6 : n ≤ 99865
    · exact key 99862 4 (by omega) (e413_low [2,7,7] 1019 99862 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c7 : n ≤ 99870
    · exact key 99864 7 (by omega) (e413_low [2,2,2,3,3,19] 73 99864 7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c8 : n ≤ 99873
    · exact key 99870 4 (by omega) (e413_low [2,3,5] 3329 99870 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c9 : n ≤ 99877
    · exact key 99872 6 (by omega) (e413_low [2,2,2,2,2] 3121 99872 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c10 : n ≤ 99881
    · exact key 99876 6 (by omega) (e413_low [2,2,3,7,29] 41 99876 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c11 : n ≤ 99885
    · exact key 99880 6 (by omega) (e413_low [2,2,2,5,11] 227 99880 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c12 : n ≤ 99886
    · exact key 99882 5 (by omega) (e413_low [2,3,3,31] 179 99882 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c13 : n ≤ 99887
    · exact key 99885 3 (by omega) (e413_low [3,5] 6659 99885 3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c14 : n ≤ 99888
    · exact key 99887 2 (by omega) (e413_low [59] 1693 99887 2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c15 : n ≤ 99893
    · exact key 99888 6 (by omega) (e413_low [2,2,2,2,3] 2081 99888 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c16 : n ≤ 99896
    · exact key 99892 5 (by omega) (e413_low [2,2,13,17] 113 99892 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c17 : n ≤ 99899
    · exact key 99896 4 (by omega) (e413_low [2,2,2] 12487 99896 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c18 : n ≤ 99900
    · exact key 99897 4 (by omega) (e413_low [3,7,67] 71 99897 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c19 : n ≤ 99907
    · exact key 99900 8 (by omega) (e413_low [2,2,3,3,3,5,5] 37 99900 8
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c20 : n ≤ 99911
    · exact key 99904 8 (by omega) (e413_low [2,2,2,2,2,2,7] 223 99904 8
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c21 : n ≤ 99913
    · exact key 99910 4 (by omega) (e413_low [2,5,97] 103 99910 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c22 : n ≤ 99917
    · exact key 99912 6 (by omega) (e413_low [2,2,2,3,23] 181 99912 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c23 : n ≤ 99918
    · exact key 99916 3 (by omega) (e413_low [2,2] 24979 99916 3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c24 : n ≤ 99923
    · exact key 99918 6 (by omega) (e413_low [2,3,3,7,13] 61 99918 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c25 : n ≤ 99925
    · exact key 99920 6 (by omega) (e413_low [2,2,2,2,5] 1249 99920 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c26 : n ≤ 99928
    · exact key 99924 5 (by omega) (e413_low [2,2,3,11] 757 99924 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c27 : n ≤ 99930
    · exact key 99927 4 (by omega) (e413_low [3,3,3] 3701 99927 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c28 : n ≤ 99933
    · exact key 99930 4 (by omega) (e413_low [2,3,5] 3331 99930 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c29 : n ≤ 99935
    · exact key 99932 4 (by omega) (e413_low [2,2,7] 3569 99932 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c30 : n ≤ 99936
    · exact key 99935 2 (by omega) (e413_low [5] 19987 99935 2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c31 : n ≤ 99943
    · exact key 99936 8 (by omega) (e413_low [2,2,2,2,2,3,3] 347 99936 8
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c32 : n ≤ 99944
    · exact key 99940 5 (by omega) (e413_low [2,2,5,19] 263 99940 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c33 : n ≤ 99949
    · exact key 99944 6 (by omega) (e413_low [2,2,2,13,31] 31 99944 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c34 : n ≤ 99951
    · exact key 99948 4 (by omega) (e413_low [2,2,3] 8329 99948 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c35 : n ≤ 99953
    · exact key 99950 4 (by omega) (e413_low [2,5,5] 1999 99950 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c36 : n ≤ 99956
    · exact key 99952 5 (by omega) (e413_low [2,2,2,2] 6247 99952 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c37 : n ≤ 99959
    · exact key 99954 6 (by omega) (e413_low [2,3,3,3,3] 617 99954 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c38 : n ≤ 99960
    · exact key 99957 4 (by omega) (e413_low [3,11,13] 233 99957 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c39 : n ≤ 99967
    · exact key 99960 8 (by omega) (e413_low [2,2,2,3,5,7,7] 17 99960 8
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c40 : n ≤ 99968
    · exact key 99966 3 (by omega) (e413_low [2,3] 16661 99966 3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c41 : n ≤ 99976
    · exact key 99968 9 (by omega) (e413_low [2,2,2,2,2,2,2,11] 71 99968 9
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c42 : n ≤ 99979
    · exact key 99975 5 (by omega) (e413_low [3,5,5,31] 43 99975 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c43 : n ≤ 99980
    · exact key 99978 3 (by omega) (e413_low [2,3] 16663 99978 3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c44 : n ≤ 99983
    · exact key 99980 4 (by omega) (e413_low [2,2,5] 4999 99980 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c45 : n ≤ 99986
    · exact key 99981 6 (by omega) (e413_low [3,3,3,7,23] 23 99981 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c46 : n ≤ 99989
    · exact key 99984 6 (by omega) (e413_low [2,2,2,2,3] 2083 99984 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c47 : n ≤ 99991
    · exact key 99988 4 (by omega) (e413_low [2,2,7] 3571 99988 4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c48 : n ≤ 99995
    · exact key 99990 6 (by omega) (e413_low [2,3,3,5,11] 101 99990 6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    by_cases c49 : n ≤ 99996
    · exact key 99992 5 (by omega) (e413_low [2,2,2,29] 431 99992 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)
    exact key 99996 5 (by omega) (e413_low [2,2,3,13] 641 99996 5
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by omega)

end Erdos413
