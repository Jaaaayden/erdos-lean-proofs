/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeMatrixRingRecognition` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeMatrixRingRecognition: copied, `import` lines removed ----
section

namespace Prove2MeMatrixRingRecognition

abbrev Vertex (R : Type*) [Ring R] := {x : R // ∃ y : R, x * y ≠ y * x}

def adjacent {R : Type*} [Ring R] (x y : Vertex R) : Prop :=
  x ≠ y ∧ x.val * y.val = y.val * x.val

def sameGraph (R : Type*) (S : Type*) [Ring R] [Ring S] : Prop :=
  ∃ f : Vertex R ≃ Vertex S, ∀ x y, adjacent x y ↔ adjacent (f x) (f y)

end Prove2MeMatrixRingRecognition

end
