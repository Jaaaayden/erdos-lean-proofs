/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeBigDescentSchurPositivity` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeBigDescentSchurPositivity: copied, `import` lines removed ----
section

namespace Prove2MeBigDescentSchurPositivity

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def AvoidsIncreasing {n : ℕ} (p : Perm n) (m : ℕ) : Prop :=
  ¬ ∃ pos : Fin m ↪o Fin n, StrictMono (fun i => p (pos i))

noncomputable def fundamental {n : ℕ} (p : Perm n) (q : ℕ) : MvPolynomial (Fin q) ℕ := by
  classical
  exact ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin q => Monotone f ∧
      ∀ i j : Fin n, j.val=i.val+1 → (p j).val+1 < (p i).val → f i < f j),
    ∏ i : Fin n, MvPolynomial.X (f i)

noncomputable def enumerator (n m q : ℕ) : MvPolynomial (Fin q) ℕ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (fun p : Perm n => AvoidsIncreasing p m), fundamental p q

def IsPartition (n : ℕ) (shape : List ℕ) : Prop :=
  shape.sum=n ∧ (∀ x ∈ shape, 0 < x) ∧ shape.Pairwise (fun a b => b ≤ a)

abbrev Cell (shape : List ℕ) := Σ i : Fin shape.length, Fin (shape.get i)

def Semistandard {q : ℕ} (shape : List ℕ) (f : Cell shape → Fin q) : Prop :=
  (∀ x y : Cell shape, x.1=y.1 → x.2.val < y.2.val → f x ≤ f y) ∧
  ∀ x y : Cell shape, x.2.val=y.2.val → x.1 < y.1 → f x < f y

noncomputable def schur (shape : List ℕ) (q : ℕ) : MvPolynomial (Fin q) ℕ := by
  classical
  exact ∑ f ∈ Finset.univ.filter (Semistandard shape : (Cell shape → Fin q) → Prop),
    ∏ x : Cell shape, MvPolynomial.X (f x)

end Prove2MeBigDescentSchurPositivity

end
