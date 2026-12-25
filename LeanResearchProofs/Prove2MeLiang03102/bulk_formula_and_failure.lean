/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeLiang03102.Defs

/-!
Proof of `Prove2MeLiang03102.bulk_formula_and_failure`, as the harness's prover wrote it; the final theorem is renamed
`Prove2MeLiang03102.bulk_formula_and_failure_proof` and the file is put in the namespace `BulkFormula`.
-/

public section

open Prove2MeLiang03102

open scoped BigOperators

namespace BulkFormula

section
def tblN : ℕ := 19623734836256638788407156093377279212995454459168628728932989960829396292483605805753622843333651561272461510490037

def fw (x a b : ℕ) : Bool :=
  Nat.testBit tblN (x * 128 +
    (if min a b < 12 then min a b else 12 + (min a b - 12) % 4) * 8 +
    (if max a b - min a b < 3 then max a b - min a b else 3 + (max a b - min a b - 3) % 5))

def opts (h : ℕ) : List ℕ :=
  (if h = 1 ∨ h = 2 then [0] else []) ++ (if 1 < h then [h-1] else []) ++
    (if 4 < h then [h-4] else [])

def Rb (x a b : ℕ) : Bool :=
  fw x a b == (((opts x).isEmpty && (opts a).isEmpty && (opts b).isEmpty) ||
    (opts x).any (fun y => !fw y a b) || (opts a).any (fun y => !fw x y b) ||
    (opts b).any (fun y => !fw x a y))

theorem Rb_box : ∀ x < 3, ∀ a < 32, ∀ b < 32, Rb x a b = true := by
  decide +kernel

theorem fw_symm (x a b : ℕ) : fw x a b = fw x b a := by
  unfold fw; rw [min_comm, max_comm]

theorem fw_sh4 (x a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) : fw x (a+4) (b+4) = fw x a b := by
  unfold fw
  have h1 : min (a+4) (b+4) = min a b + 4 := by omega
  have h2 : max (a+4) (b+4) = max a b + 4 := by omega
  have h3 : 12 ≤ min a b := by omega
  rw [h1, h2]
  congr 2
  · have : ¬ (min a b + 4 < 12) := by omega
    have h4 : ¬ (min a b < 12) := by omega
    rw [if_neg this, if_neg h4]; omega
  · have : max a b + 4 - (min a b + 4) = max a b - min a b := by omega
    rw [this]

theorem fw_sh5 (x a b : ℕ) (h : a + 3 ≤ b) : fw x a (b+5) = fw x a b := by
  unfold fw
  have h1 : min a (b+5) = a := by omega
  have h2 : max a (b+5) = b + 5 := by omega
  have h3 : min a b = a := by omega
  have h4 : max a b = b := by omega
  rw [h1, h2, h3, h4]
  congr 2
  have : ¬ (b + 5 - a < 3) := by omega
  have h5 : ¬ (b - a < 3) := by omega
  rw [if_neg this, if_neg h5]; omega

theorem fw_sh5' (x a b : ℕ) (h : b + 3 ≤ a) : fw x (a+5) b = fw x a b := by
  rw [fw_symm, fw_sh5 _ _ _ h, fw_symm]

theorem opts_lt {h y : ℕ} (hy : y ∈ opts h) : y < h := by
  unfold opts at hy
  split_ifs at hy <;> simp at hy <;> omega

theorem opts_big (h : ℕ) (hh : 4 < h) : opts h = [h-1, h-4] := by
  unfold opts
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; rfl

theorem allowed_iff (h h' : ℕ) : Allowed h h' ↔ h' ∈ opts h := by
  unfold Allowed opts
  split_ifs <;> simp <;> omega

theorem step_iff (x a b : ℕ) (Q : List ℕ) : Step [x,a,b] Q ↔
    (∃ y ∈ opts x, Q = [y,a,b]) ∨ (∃ y ∈ opts a, Q = [x,y,b]) ∨ (∃ y ∈ opts b, Q = [x,a,y]) := by
  constructor
  · rintro ⟨l, r, h, h', e1, rfl, hA⟩
    rw [allowed_iff] at hA
    rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨s, l⟩⟩⟩
    · simp at e1; obtain ⟨rfl, rfl⟩ := e1; left; exact ⟨h', hA, rfl⟩
    · simp at e1; obtain ⟨rfl, rfl, rfl⟩ := e1; right; left; exact ⟨h', hA, rfl⟩
    · simp at e1; obtain ⟨rfl, rfl, rfl, rfl⟩ := e1; right; right; exact ⟨h', hA, rfl⟩
    · simp at e1
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨[], [a,b], x, y, rfl, rfl, (allowed_iff _ _).2 hy⟩
    · exact ⟨[x], [b], a, y, rfl, rfl, (allowed_iff _ _).2 hy⟩
    · exact ⟨[x,a], [], b, y, rfl, rfl, (allowed_iff _ _).2 hy⟩

theorem Rb_sh4 (x c d : ℕ) : Rb x (c+20) (d+20) = Rb x (c+16) (d+16) := by
  have key : ∀ y u v, 12 ≤ u → 12 ≤ v → fw y (u+4) (v+4) = fw y u v := fw_sh4
  unfold Rb
  rw [opts_big (c+20) (by omega), opts_big (c+16) (by omega), opts_big (d+20) (by omega), opts_big (d+16) (by omega)]
  have e0 : ∀ y, fw y (c+20) (d+20) = fw y (c+16) (d+16) := fun y => by simpa using key y (c+16) (d+16) (by omega) (by omega)
  have e1 : fw x (c+19) (d+20) = fw x (c+15) (d+16) := by simpa using key x (c+15) (d+16) (by omega) (by omega)
  have e2 : fw x (c+16) (d+20) = fw x (c+12) (d+16) := by simpa using key x (c+12) (d+16) (by omega) (by omega)
  have e3 : fw x (c+20) (d+19) = fw x (c+16) (d+15) := by simpa using key x (c+16) (d+15) (by omega) (by omega)
  have e4 : fw x (c+20) (d+16) = fw x (c+16) (d+12) := by simpa using key x (c+16) (d+12) (by omega) (by omega)
  simp only [List.any_cons, List.any_nil, List.isEmpty_cons, show c+20-1 = c+19 by omega, show c+20-4 = c+16 by omega,
    show d+20-1 = d+19 by omega, show d+20-4 = d+16 by omega, show c+16-1 = c+15 by omega, show c+16-4 = c+12 by omega,
    show d+16-1 = d+15 by omega, show d+16-4 = d+12 by omega, e0, e1, e2, e3, e4]

theorem any_congr' {g g' : ℕ → Bool} : ∀ l : List ℕ, (∀ y ∈ l, g y = g' y) → l.any g = l.any g'
  | [], _ => rfl
  | y :: l, h => by
    simp only [List.any_cons]
    rw [h y (by simp), any_congr' l (fun z hz => h z (by simp [hz]))]

theorem Rb_sh5 (x a e : ℕ) : Rb x a (a+12+e) = Rb x a (a+7+e) := by
  have key : ∀ y u v, u + 3 ≤ v → fw y u (v+5) = fw y u v := fw_sh5
  unfold Rb
  rw [opts_big (a+12+e) (by omega), opts_big (a+7+e) (by omega)]
  have e0 : ∀ y, fw y a (a+12+e) = fw y a (a+7+e) := fun y => by
    rw [show a+12+e = a+7+e+5 by omega, key y a (a+7+e) (by omega)]
  have e1 : fw x a (a+12+e-1) = fw x a (a+7+e-1) := by
    rw [show a+12+e-1 = a+7+e-1+5 by omega, key x a (a+7+e-1) (by omega)]
  have e2 : fw x a (a+12+e-4) = fw x a (a+7+e-4) := by
    rw [show a+12+e-4 = a+7+e-4+5 by omega, key x a (a+7+e-4) (by omega)]
  have e3 : (opts a).any (fun y => !fw x y (a+12+e)) = (opts a).any (fun y => !fw x y (a+7+e)) := by
    apply any_congr'
    intro y hy
    have := opts_lt hy
    rw [show a+12+e = a+7+e+5 by omega, key x y (a+7+e) (by omega)]
  simp only [List.any_cons, List.any_nil, List.isEmpty_cons, e0, e1, e2, e3]

theorem Rb_sh5' (x a e : ℕ) : Rb x (a+12+e) a = Rb x (a+7+e) a := by
  have key : ∀ y u v, u + 3 ≤ v → fw y (v+5) u = fw y v u := fun y u v h => fw_sh5' y v u h
  unfold Rb
  rw [opts_big (a+12+e) (by omega), opts_big (a+7+e) (by omega)]
  have e0 : ∀ y, fw y (a+12+e) a = fw y (a+7+e) a := fun y => by
    rw [show a+12+e = a+7+e+5 by omega, key y a (a+7+e) (by omega)]
  have e1 : fw x (a+12+e-1) a = fw x (a+7+e-1) a := by
    rw [show a+12+e-1 = a+7+e-1+5 by omega, key x a (a+7+e-1) (by omega)]
  have e2 : fw x (a+12+e-4) a = fw x (a+7+e-4) a := by
    rw [show a+12+e-4 = a+7+e-4+5 by omega, key x a (a+7+e-4) (by omega)]
  have e3 : (opts a).any (fun y => !fw x (a+12+e) y) = (opts a).any (fun y => !fw x (a+7+e) y) := by
    apply any_congr'
    intro y hy
    have := opts_lt hy
    rw [show a+12+e = a+7+e+5 by omega, key x y (a+7+e) (by omega)]
  simp only [List.any_cons, List.any_nil, List.isEmpty_cons, e0, e1, e2, e3]

theorem Rb_all (x : ℕ) (hx : x < 3) : ∀ n a b, a + b ≤ n → Rb x a b = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    by_cases h1 : 20 ≤ a ∧ 20 ≤ b
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 20 := ⟨a - 20, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 20 := ⟨b - 20, by omega⟩
      rw [Rb_sh4]; exact ih (c+16+(d+16)) (by omega) _ _ le_rfl
    by_cases h2 : a + 12 ≤ b
    · obtain ⟨e, rfl⟩ : ∃ e, b = a + 12 + e := ⟨b - a - 12, by omega⟩
      rw [Rb_sh5]; exact ih (a + (a+7+e)) (by omega) _ _ le_rfl
    by_cases h3 : b + 12 ≤ a
    · obtain ⟨e, rfl⟩ : ∃ e, a = b + 12 + e := ⟨a - b - 12, by omega⟩
      rw [Rb_sh5']; exact ih ((b+7+e) + b) (by omega) _ _ le_rfl
    exact Rb_box x hx a (by omega) b (by omega)

theorem wins_iff : ∀ n x a b, x < 3 → x + a + b ≤ n → (winsUpTo n [x,a,b] ↔ fw x a b = true) := by
  intro n
  induction n with
  | zero =>
    intro x a b hx h
    obtain ⟨rfl, rfl, rfl⟩ : x = 0 ∧ a = 0 ∧ b = 0 := by omega
    simp only [winsUpTo, true_iff]; decide
  | succ n ih =>
    intro x a b hx h
    have hR := Rb_all x hx _ a b le_rfl
    have i1 : ∀ y ∈ opts x, (winsUpTo n [y,a,b] ↔ fw y a b = true) := fun y hy => by
      have := opts_lt hy; exact ih y a b (by omega) (by omega)
    have i2 : ∀ y ∈ opts a, (winsUpTo n [x,y,b] ↔ fw x y b = true) := fun y hy => by
      have := opts_lt hy; exact ih x y b (by omega) (by omega)
    have i3 : ∀ y ∈ opts b, (winsUpTo n [x,a,y] ↔ fw x a y = true) := fun y hy => by
      have := opts_lt hy; exact ih x a y (by omega) (by omega)
    simp only [Rb, beq_iff_eq] at hR
    rw [hR]
    simp only [winsUpTo, step_iff, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.isEmpty_iff, Bool.not_eq_true', or_and_right, exists_or]
    simp only [not_or, not_exists, not_and]
    constructor
    · rintro (⟨h1,h2,h3⟩ | ⟨Q,⟨y,hy,rfl⟩,hw⟩ | ⟨Q,⟨y,hy,rfl⟩,hw⟩ | ⟨Q,⟨y,hy,rfl⟩,hw⟩)
      · left; left; left
        refine ⟨⟨?_,?_⟩,?_⟩ <;> rw [List.eq_nil_iff_forall_not_mem] <;> intro y hy
        · exact h1 _ y hy rfl
        · exact h2 _ y hy rfl
        · exact h3 _ y hy rfl
      · left; left; right; exact ⟨y, hy, by rw [i1 y hy] at hw; simpa using hw⟩
      · left; right; exact ⟨y, hy, by rw [i2 y hy] at hw; simpa using hw⟩
      · right; exact ⟨y, hy, by rw [i3 y hy] at hw; simpa using hw⟩
    · rintro (((⟨⟨h1,h2⟩,h3⟩ | ⟨y,hy,hf⟩) | ⟨y,hy,hf⟩) | ⟨y,hy,hf⟩)
      · left; refine ⟨?_,?_,?_⟩ <;> intro Q y hy <;> simp_all
      · right; left; exact ⟨_, ⟨y,hy,rfl⟩, by rw [i1 y hy]; simp [hf]⟩
      · right; right; left; exact ⟨_, ⟨y,hy,rfl⟩, by rw [i2 y hy]; simp [hf]⟩
      · right; right; right; exact ⟨_, ⟨y,hy,rfl⟩, by rw [i3 y hy]; simp [hf]⟩

theorem winning_iff (a b : ℕ) : winning [2,a,b] ↔ fw 2 a b = true := by
  unfold winning
  exact wins_iff _ 2 a b (by norm_num) (by simp; omega)

theorem fw_red4 (x u v : ℕ) (hu : 12 ≤ u) (hv : 12 ≤ v) : ∀ k, fw x (u+4*k) (v+4*k) = fw x u v
  | 0 => rfl
  | k+1 => by
    rw [show u + 4*(k+1) = (u+4*k)+4 by ring, show v + 4*(k+1) = (v+4*k)+4 by ring,
      fw_sh4 _ _ _ (by omega) (by omega), fw_red4 x u v hu hv k]

theorem fw_red5 (x u v : ℕ) (h : u + 3 ≤ v) : ∀ k, fw x u (v+5*k) = fw x u v
  | 0 => rfl
  | k+1 => by
    rw [show v + 5*(k+1) = (v+5*k)+5 by ring, fw_sh5 _ _ _ (by omega), fw_red5 x u v h k]

theorem diag_fail (p : ℕ) (r g : ℕ) (hr : fw 2 (12+r) (12+r+g) ≠ fw 2 (12+r+p) (12+r+g+p)) :
    ¬ DiagonalPeriod p := by
  rintro ⟨b, hb⟩
  have := hb (12 + r + 4*b) g (by omega)
  rw [winning_iff, winning_iff] at this
  apply hr
  have e1 := fw_red4 2 (12+r) (12+r+g) (by omega) (by omega) b
  have e2 := fw_red4 2 (12+r+p) (12+r+g+p) (by omega) (by omega) b
  rw [← e1, ← e2]
  rw [show 12 + r + 4*b + g = 12 + r + g + 4*b by ring, show 12 + r + 4*b + p = 12 + r + p + 4*b by ring,
    show 12 + r + g + 4*b + p = 12 + r + g + p + 4*b by ring] at this
  exact Bool.eq_iff_iff.mpr this

theorem edge_fail (p : ℕ) (r : ℕ) (hr : fw 2 2 (5+r) ≠ fw 2 2 (5+r+p)) :
    ¬ EdgePeriod p := by
  rintro ⟨b, hb⟩
  have := hb (3 + r + 5*b) (by omega)
  rw [winning_iff, winning_iff] at this
  apply hr
  have e1 := fw_red5 2 2 (5+r) (by omega) b
  have e2 := fw_red5 2 2 (5+r+p) (by omega) b
  rw [← e1, ← e2]
  rw [show 2 + (3 + r + 5*b) = 5 + r + 5*b by ring, show 5 + r + 5*b + p = 5 + r + p + 5*b by ring] at this
  exact Bool.eq_iff_iff.mpr this

theorem Prove2MeLiang03102.exact_periods :
    IsLeast {p | 0 < p ∧ DiagonalPeriod p} 4 ∧
    IsLeast {p | 0 < p ∧ EdgePeriod p} 5 := by
  refine ⟨⟨⟨by norm_num, ⟨12, fun m g hm => ?_⟩⟩, ?_⟩, ⟨⟨by norm_num, ⟨3, fun g hg => ?_⟩⟩, ?_⟩⟩
  · rw [winning_iff, winning_iff, fw_sh4 _ _ _ (by omega) (by omega)]
  · rintro p ⟨hp, hd⟩
    by_contra hc
    interval_cases p
    · exact diag_fail 1 1 2 (by decide) hd
    · exact diag_fail 2 0 2 (by decide) hd
    · exact diag_fail 3 0 2 (by decide) hd
  · rw [winning_iff, winning_iff, fw_sh5 _ _ _ (by omega)]
  · rintro p ⟨hp, hd⟩
    by_contra hc
    interval_cases p
    · exact edge_fail 1 0 (by decide) hd
    · exact edge_fail 2 3 (by decide) hd
    · exact edge_fail 3 0 (by decide) hd
    · exact edge_fail 4 1 (by decide) hd
end

theorem Prove2MeLiang03102.bulk_formula_and_failure_proof :
    (∀ m g : ℕ, 12 ≤ m →
      (¬ winning [2,m,m+g] ↔ (g=2 ∧ (m%4=0 ∨ m%4=1)) ∨ (3 ≤ g ∧ g%5=2))) ∧
    (∀ k : ℕ, 3 ≤ k → ¬ winning [2,4*k+1,4*k+3] ∧ winning [2,4*k+6,4*k+8]) := by
  have tab : ∀ r < 4, ∀ t < 8, ((¬ Nat.testBit tblN (2*128 + (12 + r)*8 + t) = true) ↔
      ((t=2 ∧ (r=0 ∨ r=1)) ∨ t=7)) := by decide +kernel
  have P1 : ∀ m g : ℕ, 12 ≤ m →
      (¬ winning [2,m,m+g] ↔ (g=2 ∧ (m%4=0 ∨ m%4=1)) ∨ (3 ≤ g ∧ g%5=2)) := by
    intro m g hm
    rw [winning_iff]
    unfold fw
    have h1 : min m (m+g) = m := by omega
    have h2 : max m (m+g) - m = g := by omega
    rw [h1, h2, if_neg (by omega)]
    have := tab ((m-12)%4) (Nat.mod_lt _ (by norm_num))
      (if g < 3 then g else 3 + (g-3)%5) (by split_ifs <;> omega)
    rw [this]
    split_ifs with hg <;> omega
  refine ⟨P1, fun k hk => ⟨?_, ?_⟩⟩
  · have := (P1 (4*k+1) 2 (by omega)).2 (Or.inl ⟨rfl, Or.inr (by omega)⟩)
    simpa using this
  · by_contra hc
    have := (P1 (4*k+6) 2 (by omega)).1 (by simpa using hc)
    omega

end BulkFormula
