import Mathlib

namespace Prove2MeMulticolorSteinerSails

abbrev System (n : ℕ) := Finset (Finset (Fin n))
abbrev Block {n : ℕ} (F : System n) := {B : Finset (Fin n) // B ∈ F}

def Linear {n : ℕ} (F : System n) : Prop :=
  (∀ B ∈ F, B.card=3) ∧ ∀ B ∈ F, ∀ D ∈ F, B ≠ D → (B ∩ D).card ≤ 1

def Steiner {n : ℕ} (F : System n) : Prop :=
  Linear F ∧ ∀ x y : Fin n, x ≠ y → ∃ B ∈ F, x ∈ B ∧ y ∈ B

def Sail {n t : ℕ} {F : System n} (color : Block F → Fin t)
    (W : Finset (Fin n)) (p : Fin n) (D : Block F) : Prop :=
  p ∈ W ∧ p ∉ D.val ∧ D.val ⊆ W ∧
  ∀ x ∈ D.val, ∃ B : Block F,
    p ∈ B.val ∧ x ∈ B.val ∧ B.val ⊆ W ∧ color B=color D

noncomputable def sailCount {n t : ℕ} {F : System n} (color : Block F → Fin t)
    (W : Finset (Fin n)) : ℕ :=
  Set.ncard {z : Fin n × Block F | Sail color W z.1 z.2}

def HasDensity {n t : ℕ} (F : System n) (δ c : ℝ) : Prop :=
  ∀ color : Block F → Fin t, ∀ W : Finset (Fin n),
    δ*n ≤ (W.card : ℝ) → c*(n : ℝ)^3 ≤ (sailCount color W : ℝ)

noncomputable def goodFraction (n t : ℕ) (δ c : ℝ) : ℝ :=
  (Set.ncard {F : System n | Steiner F ∧ HasDensity (t := t) F δ c} : ℝ) /
    (Set.ncard {F : System n | Steiner F} : ℝ)

end Prove2MeMulticolorSteinerSails
