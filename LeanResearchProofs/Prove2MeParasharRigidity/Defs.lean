/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeParasharRigidity` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeParasharRigidity: copied, `import` lines removed ----
section

open scoped Classical
open Filter Topology

namespace Prove2MeParasharRigidity

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

def upper {n : ℕ} {R : Type*} [Zero R] (x : Mat n R) : Prop :=
  ∀ i j, j < i → x i j = 0

def bidiag {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) : Mat n R :=
  Matrix.of fun i j => if i = j then c i else if i.val + 1 = j.val then 1 else 0

end Prove2MeParasharRigidity

end
