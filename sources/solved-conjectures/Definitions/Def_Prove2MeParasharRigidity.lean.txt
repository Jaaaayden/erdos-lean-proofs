import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeParasharRigidity

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

def upper {n : ℕ} {R : Type*} [Zero R] (x : Mat n R) : Prop :=
  ∀ i j, j < i → x i j = 0

def bidiag {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) : Mat n R :=
  Matrix.of fun i j => if i = j then c i else if i.val + 1 = j.val then 1 else 0

end Prove2MeParasharRigidity
