/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Recognizing matrix rings by their commuting graphs

This is the statement a reader audits. It is `Prove2MeMatrixRingRecognition.recognition` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/akbari-ghandehari-hadian-mohammadian-commuting-graphs/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeMatrixRingRecognition.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeMatrixRingRecognition/recognition.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open Prove2MeMatrixRingRecognition

theorem Prove2MeMatrixRingRecognition.recognition (F : Type*) [Field F] [Finite F] (m : ℕ) (hm : 2 ≤ m)
    (R : Type*) [Ring R] (h : sameGraph R (Matrix (Fin m) (Fin m) F)) :
    Nonempty (R ≃+* Matrix (Fin m) (Fin m) F) := by
  sorry

