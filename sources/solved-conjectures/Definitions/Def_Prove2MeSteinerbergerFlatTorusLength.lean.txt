import Mathlib

namespace Prove2MeSteinerbergerFlatTorusLength

abbrev Coordinates (d : ℕ) := Fin d → ℝ
abbrev Direction (d : ℕ) := Fin d → ℤ

def Periodic {d : ℕ} (f : Coordinates d → ℝ) : Prop :=
  ∀ x : Coordinates d, ∀ v : Direction d, f (fun i => x i+(v i : ℝ))=f x

def Primitive {d : ℕ} (v : Direction d) : Prop :=
  v ≠ 0 ∧ ∀ g : ℤ, (∀ i, g ∣ v i) → g=1 ∨ g= -1

noncomputable def average {d : ℕ} (f : Coordinates d → ℝ) (x : Coordinates d)
    (v : Direction d) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (fun i => x i+t*(v i : ℝ))

noncomputable def length {d : ℕ} (v : Direction d) : ℝ :=
  Real.sqrt (∑ i, ((v i : ℤ) : ℝ)^2)

def Maximizes {d : ℕ} (f : Coordinates d → ℝ) (x : Coordinates d) (v : Direction d) : Prop :=
  v ≠ 0 ∧ ∀ y : Coordinates d, ∀ w : Direction d, w ≠ 0 → |average f y w| ≤ |average f x v|

noncomputable def family (m N : ℕ) (x : Coordinates (m+2)) : ℝ :=
  (∑ i : Fin m, Real.cos (2*Real.pi*x (Fin.castAdd 2 i))) +
  Real.exp (-((N : ℝ)^2))*Real.cos (2*Real.pi*
    ((N : ℝ)*x (Fin.castSucc (Fin.last m))+x (Fin.last (m+1))))

end Prove2MeSteinerbergerFlatTorusLength
