import Mathlib

namespace Prove2MeMatrixRingRecognition

abbrev Vertex (R : Type*) [Ring R] := {x : R // ∃ y : R, x * y ≠ y * x}

def adjacent {R : Type*} [Ring R] (x y : Vertex R) : Prop :=
  x ≠ y ∧ x.val * y.val = y.val * x.val

def sameGraph (R : Type*) (S : Type*) [Ring R] [Ring S] : Prop :=
  ∃ f : Vertex R ≃ Vertex S, ∀ x y, adjacent x y ↔ adjacent (f x) (f y)

end Prove2MeMatrixRingRecognition
