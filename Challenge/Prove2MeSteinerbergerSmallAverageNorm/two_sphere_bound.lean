/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Sharp cumulative growth with exponent 7/8 on the two-sphere

This is the statement a reader audits. It is `Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/steinerberger-small-average-eigenfunction-norms/two-sphere-bound.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeSteinerbergerSmallAverageNorm.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeSteinerbergerSmallAverageNorm/two_sphere_bound.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeSteinerbergerSmallAverageNorm: copied, `import` lines removed ----
section

namespace Prove2MeSteinerbergerSmallAverageNorm

open MeasureTheory

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Ambient n) 1
abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℝ

noncomputable def surface (n : ℕ) : Measure (Sphere n) :=
  let μ := (volume : Measure (Ambient n)).toSphere
  (μ Set.univ)⁻¹ • μ

noncomputable def value {n : ℕ} (p : Poly n) (x : Sphere n) : ℝ :=
  MvPolynomial.eval (fun i => x.val i) p

def Harmonic {n : ℕ} (k : ℕ) (p : Poly n) : Prop :=
  p.IsHomogeneous k ∧ (∑ i : Fin (n+1), MvPolynomial.pderiv i (MvPolynomial.pderiv i p))=0

noncomputable def harmonicNorm {n : ℕ} (p : Poly n) (q : ENNReal) : ℝ :=
  (eLpNorm (value p) q (surface n)).toReal

noncomputable def scalar {n : ℕ} (p q : Poly n) : ℝ :=
  ∫ x : Sphere n, value p x*value q x ∂(surface n)

def Orthonormal {n : ℕ} {I : Type*} (b : I → Poly n) : Prop :=
  (∀ i, scalar (b i) (b i)=1) ∧ ∀ i j, i ≠ j → scalar (b i) (b j)=0


def OrderedEigenbasis {n : ℕ} (degree : ℕ → ℕ) (b : ℕ → Poly n) : Prop :=
  Monotone degree ∧ Orthonormal b ∧ (∀ i, Harmonic (degree i) (b i)) ∧
  ∀ k p, Harmonic k p → p ∈ Submodule.span ℝ {p' | ∃ i, degree i=k ∧ b i=p'}

noncomputable def cumulative {n : ℕ} (b : ℕ → Poly n) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, harmonicNorm (b j) 1

end Prove2MeSteinerbergerSmallAverageNorm

end

open Prove2MeSteinerbergerSmallAverageNorm

open scoped BigOperators

theorem Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound :
    (∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 2, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        cumulative b N ≤ C*(N : ℝ)^((7 : ℝ)/8)) ∧
    (∀ degree : ℕ → ℕ, ∀ b : ℕ → Poly 2, OrderedEigenbasis degree b →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
        c*(N : ℝ)^((7 : ℝ)/8) ≤ cumulative b N) := by
  sorry

