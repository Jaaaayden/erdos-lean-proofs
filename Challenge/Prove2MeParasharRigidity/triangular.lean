/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Two triangular rigidity statements for regular principal series

This is the statement a reader audits. It is `Prove2MeParasharRigidity.triangular` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/parashar-gln-regular-principal-series/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeParasharRigidity.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeParasharRigidity/triangular.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open scoped Classical
open Filter Topology

open Prove2MeParasharRigidity

theorem Prove2MeParasharRigidity.triangular {n : ℕ} {R : Type*} [CommRing R]
    (c : Fin n → R) (x : Mat n R) :
    (∀ m : Mat n R, upper m → (∀ i, m i i = c i) → bidiag c * x = x * m → upper x) ∧
    ((∀ i j, j ≤ i → (x * bidiag c - bidiag c * x) i j = 0) → upper x) := by
  sorry

