/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeSteinerbergerHyperbolicGeodesics` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeSteinerbergerHyperbolicGeodesics: copied, `import` lines removed ----
section

namespace Prove2MeSteinerbergerHyperbolicGeodesics

open MeasureTheory

abbrev Plane := ℝ × ℝ
abbrev Half := {p : Plane | 0 < p.2}

def Upper : Set Plane := {p | 0 < p.2}

def Orbit {Γ : Type*} [Group Γ] [MulAction Γ Half] (p q : Half) : Prop :=
  ∃ g : Γ, g • p=q

def Mobius {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) : Prop :=
  ∃ a b c d : ℝ, a*d-b*c=1 ∧ ∀ p : Half,
    let x := p.val.1
    let y := p.val.2
    let den := (c*x+d)^2+(c*y)^2
    ((g • p).val.1=((a*x+b)*(c*x+d)+a*c*y^2)/den) ∧
    ((g • p).val.2=y/den)

def CompactHyperbolicAction (Γ : Type*) [Group Γ] [MulAction Γ Half] : Prop :=
  (∀ g : Γ, Mobius g) ∧
  (∀ g : Γ, ∀ p : Half, g • p=p → g=1) ∧
  (∀ K : Set Half, IsCompact K → {g : Γ | ∃ p ∈ K, g • p ∈ K}.Finite) ∧
  ∃ K : Set Half, IsCompact K ∧ ∀ p : Half, ∃ g : Γ, g • p ∈ K

noncomputable def areaDensity (p : Plane) : ℝ := 1/p.2^2

def FundamentalRegion (Γ : Type*) [Group Γ] [MulAction Γ Half] (D : Set Plane) : Prop :=
  MeasurableSet D ∧ D ⊆ Upper ∧
  (∀ p : Half, ∃! q : Half, q.val ∈ D ∧ Orbit (Γ := Γ) p q) ∧
  Integrable areaDensity ((volume : Measure Plane).restrict D) ∧
  0 < ∫ p in D, areaDensity p

def SmoothMeanZero (Γ : Type*) [Group Γ] [MulAction Γ Half] (D : Set Plane)
    (f : Plane → ℝ) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k f Upper) ∧ (∀ g : Γ, ∀ p : Half, f (g • p).val=f p.val) ∧
  Integrable (fun p => f p*areaDensity p) ((volume : Measure Plane).restrict D) ∧
  (∫ p in D, f p*areaDensity p)=0

noncomputable def distance (p q : Half) : ℝ :=
  let u := 1+((p.val.1-q.val.1)^2+(p.val.2-q.val.2)^2)/(2*p.val.2*q.val.2)
  Real.log (u+Real.sqrt (u^2-1))

def Closed (Γ : Type*) [Group Γ] [MulAction Γ Half] (c : ℝ → Half) (T : ℝ) : Prop :=
  0 < T ∧ (∀ s t : ℝ, distance (c s) (c t)=|s-t|) ∧
  ∃ g : Γ, ∀ t : ℝ, g • c t=c (t+T)

def SimpleClosed (Γ : Type*) [Group Γ] [MulAction Γ Half] (c : ℝ → Half) (T : ℝ) : Prop :=
  Closed Γ c T ∧ ∀ s ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico 0 T,
    Orbit (Γ := Γ) (c s) (c t) → s=t

noncomputable def mean (f : Plane → ℝ) (c : ℝ → Half) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, f (c t).val)/T

end Prove2MeSteinerbergerHyperbolicGeodesics

end
