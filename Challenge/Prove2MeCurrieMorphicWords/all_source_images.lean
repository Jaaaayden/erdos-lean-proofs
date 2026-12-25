/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Exact complexity and unattained exponent for every listed morphism

This is the statement a reader audits. It is `Prove2MeCurrieMorphicWords.all_source_images` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/currie-conjecture-19/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeCurrieMorphicWords.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeCurrieMorphicWords/all_source_images.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeCurrieMorphicWords: copied, `import` lines removed ----
section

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

end

open Prove2MeCurrieMorphicWords

open scoped BigOperators

theorem Prove2MeCurrieMorphicWords.all_source_images (lam : ℝ) (_hlam : 1<lam ∧ lam<2 ∧ lam^3-2*lam^2+lam-1=0) :
    (∀ h ∈ forwardImages, HasProperties h gamma 0 (2+1/(lam^2-1))) ∧
    (∀ h ∈ reverseImages, HasProperties h gammaReverse 2 (2+1/(lam^2-1))) := by
  sorry

