/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeProjectiveRigidity` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeProjectiveRigidity: copied, `import` lines removed ----
section

namespace Prove2MeProjectiveRigidity

abbrev Point := Fin 2 → ℝ

def LineNull (μ : MeasureTheory.Measure Point) : Prop :=
  ∀ (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) → μ {p | a*p 0 + b*p 1 = c} = 0

def support (μ : MeasureTheory.Measure Point) : Set Point :=
  {p | ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≠ 0}

def liftPoint (p : Point) : Fin 3 → ℝ := ![p 0, p 1, 1]

noncomputable def orientation (a b c : Point) : ℤ :=
  let d := (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)
  if 0 < d then 1 else if d < 0 then -1 else 0

noncomputable def orientationLaw (μ : MeasureTheory.Measure Point) (n : ℕ) :
    MeasureTheory.Measure (Fin n × Fin n × Fin n → ℤ) :=
  MeasureTheory.Measure.map (fun p : Fin n → Point => fun (i,j,k) =>
    orientation (p i) (p j) (p k)) (MeasureTheory.Measure.pi (fun _ : Fin n => μ))

noncomputable def project (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Point) : Point :=
  let v := A.mulVec (liftPoint p)
  ![v 0 / v 2, v 1 / v 2]

end Prove2MeProjectiveRigidity

end
