import Mathlib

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
