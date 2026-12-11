/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit c55315795107a6066f6203446ec8d0b6c2398fc2).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeMulticolorSteinerSails` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeMulticolorSteinerSails: copied, `import` lines removed ----
section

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

end
