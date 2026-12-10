/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit c55315795107a6066f6203446ec8d0b6c2398fc2).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeErdosBlockingTranslationPlanes` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeErdosBlockingTranslationPlanes: copied, `import` lines removed ----
section

namespace Prove2MeErdosBlockingTranslationPlanes

abbrev Vector (K : Type*) (e : ℕ) := Fin (2*e) → K
abbrev Direction {K : Type*} [Field K] {e : ℕ} (S : Finset (Submodule K (Vector K e))) :=
  {D : Submodule K (Vector K e) // D ∈ S}
abbrev Point {K : Type*} [Field K] {e : ℕ} (S : Finset (Submodule K (Vector K e))) :=
  Vector K e ⊕ Direction S

def Spread {K : Type*} [Field K] {e : ℕ} (S : Finset (Submodule K (Vector K e))) : Prop :=
  (∀ D ∈ S, Module.finrank K D=e) ∧
  ∀ v : Vector K e, v ≠ 0 → ∃! D : Submodule K (Vector K e), D ∈ S ∧ v ∈ D

def projectiveLine {K : Type*} [Field K] {e : ℕ} {S : Finset (Submodule K (Vector K e))}
    (D : Direction S) (a : Vector K e) : Set (Point S) :=
  {x | match x with
  | .inl v => v-a ∈ D.val
  | .inr E => E=D}

def infinity {K : Type*} [Field K] {e : ℕ} (S : Finset (Submodule K (Vector K e))) : Set (Point S) :=
  Set.range Sum.inr

def bound (p d e : ℕ) : ℕ :=
  if e+1 ≤ d then 1+p^e*((p^(e+1)-1)/(p-1)) else p^(e^2)+1

end Prove2MeErdosBlockingTranslationPlanes

end
