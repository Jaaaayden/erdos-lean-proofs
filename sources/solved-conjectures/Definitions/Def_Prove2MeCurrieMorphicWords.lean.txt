import Mathlib

namespace Prove2MeCurrieMorphicWords

abbrev Letter := Fin 3
abbrev Word := List Letter
abbrev Morphism := Letter → Word

def applyMorphism (h : Morphism) (w : Word) : Word :=
  w.flatMap h

def gamma : Morphism := ![[0,1],[2],[0,2]]

def gammaReverse : Morphism := ![[1,0],[2],[2,0]]

def forwardImages : List Morphism := [
  ![[2, 1, 0], [2, 0], [2, 1]],
  ![[0, 2], [0, 2, 1], [0, 2, 1, 2, 1]],
  ![[2], [0], [1]],
  ![[1, 0, 2], [2], [1]],
  ![[1, 2, 1, 0, 2, 0, 2], [1, 2, 1, 0, 2], [1, 2, 1, 0, 2, 0, 2, 1, 0, 2]],
  ![[1, 2, 1, 0, 2, 0, 2, 1, 0, 2], [1, 2, 1, 0, 2, 0, 2], [1, 2, 1, 0, 2, 0, 2, 1, 0, 2, 0, 2]],
  ![[0, 2, 1, 2, 0, 1, 2, 1, 2], [0, 2, 1, 2, 0, 1, 2], [0, 2, 1, 2, 0, 1, 2, 1, 2, 0, 1, 2]],
  ![[2, 1, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 1, 1, 0, 2], [2, 1, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2], [2, 1, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 1, 1, 0, 2, 2, 1, 1, 0, 2]]]

def reverseImages : List Morphism := [
  ![[2], [0], [1]],
  ![[0], [2], [2, 1]],
  ![[1], [0], [2]],
  ![[1, 2], [0, 1, 2], [0, 1, 0, 1, 2]],
  ![[2, 0, 1], [2, 1], [0, 1]],
  ![[1, 0, 2], [1], [2]],
  ![[1, 0, 2, 1, 2], [0, 2, 1, 2], [0, 2, 1, 0, 2, 1, 2]],
  ![[2, 1, 2, 0, 2, 1, 0], [2, 0, 2, 1, 0], [2, 0, 2, 1, 2, 0, 2, 1, 0]],
  ![[1, 2, 1, 2, 0, 1, 2, 1, 0], [1, 2, 0, 1, 2, 1, 0], [1, 2, 0, 1, 2, 1, 2, 0, 1, 2, 1, 0]],
  ![[1, 2, 0, 1, 2, 1, 2, 0, 1, 0], [1, 2, 1, 2, 0, 1, 0], [1, 2, 1, 2, 0, 1, 2, 1, 2, 0, 1, 0]],
  ![[1, 2, 1, 2, 0, 1, 0], [1, 2, 0, 1, 0], [1, 2, 0, 1, 2, 1, 2, 0, 1, 0]],
  ![[2, 2, 1, 1, 0, 2, 2, 1, 0], [2, 1, 1, 0, 2, 2, 1, 0], [2, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 0]]]

def IsFactor (h g : Morphism) (seed : Letter) (u : Word) : Prop :=
  ∃ j : ℕ, ∃ left right : Word,
    applyMorphism h (((applyMorphism g)^[j]) [seed]) = left++u++right

def HasPeriod (u : Word) (q : ℕ) : Prop :=
  0<q ∧ q ≤ u.length ∧
    ∀ i : ℕ, i+q<u.length → u.getD i 0 = u.getD (i+q) 0

def Exponents (h g : Morphism) (seed : Letter) : Set ℝ :=
  {t | ∃ (u : Word) (q : ℕ), IsFactor h g seed u ∧ HasPeriod u q ∧
    t=(u.length : ℝ)/(q : ℝ)}

def HasProperties (h g : Morphism) (seed : Letter) (μ : ℝ) : Prop :=
  (∀ n : ℕ, {u : Word | u.length=n ∧ IsFactor h g seed u}.ncard=2*n+1) ∧
    sSup (Exponents h g seed)=μ ∧ ∀ t ∈ Exponents h g seed, t<μ

end Prove2MeCurrieMorphicWords
