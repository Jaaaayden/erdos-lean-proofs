/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Explicit higher-dimensional analytic family with exact growing optimal length

This is the statement a reader audits. It is `Prove2MeSteinerbergerFlatTorusLength.unstable_length` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/steinerberger-flat-torus-length/unstable-length.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeSteinerbergerFlatTorusLength.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeSteinerbergerFlatTorusLength/unstable_length.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeSteinerbergerFlatTorusLength: copied, `import` lines removed ----
section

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

end

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

theorem Prove2MeSteinerbergerFlatTorusLength.unstable_length (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    let f := family m N
    (∃ x : Coordinates (m+2), ∃ v : Direction (m+2), Primitive v ∧
      Maximizes f x v ∧ |average f x v|=(m : ℝ)+Real.exp (-((N : ℝ)^2)) ∧
      length v=Real.sqrt (1+(N : ℝ)^2)) ∧
    (∀ x : Coordinates (m+2), ∀ v : Direction (m+2), Primitive v → Maximizes f x v →
      Real.sqrt (1+(N : ℝ)^2) ≤ length v) := by
  sorry

