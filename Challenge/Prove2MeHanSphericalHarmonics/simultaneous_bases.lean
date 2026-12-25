/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Simultaneous strong norm growth for a single choice of bases

This is the statement a reader audits. It is `Prove2MeHanSphericalHarmonics.simultaneous_bases` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/han-spherical-harmonic-saturation/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeHanSphericalHarmonics.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeHanSphericalHarmonics/simultaneous_bases.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeHanSphericalHarmonics: copied, `import` lines removed ----
section

namespace Prove2MeHanSphericalHarmonics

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


def BasisOf {n m : ℕ} (k : ℕ) (b : Fin m → Poly n) : Prop :=
  Orthonormal b ∧ (∀ i, Harmonic k (b i)) ∧
  ∀ p, Harmonic k p → p ∈ Submodule.span ℝ (Set.range b)

noncomputable def reciprocal (p : ENNReal) : ℝ := if p=⊤ then 0 else p.toReal⁻¹

noncomputable def exponent (n : ℕ) (p : ENNReal) : ℝ :=
  max (((n : ℝ)-1)/2*(1/2-reciprocal p)) ((n : ℝ)*(1/2-reciprocal p)-1/2)

end Prove2MeHanSphericalHarmonics

end

open Prove2MeHanSphericalHarmonics

open scoped BigOperators

theorem Prove2MeHanSphericalHarmonics.simultaneous_bases (n : ℕ) (hn : 2 ≤ n) :
    ∃ size : ℕ → ℕ, ∃ b : ∀ k : ℕ, Fin (size k) → Poly n,
      (∀ k : ℕ, 1 ≤ k → BasisOf k (b k)) ∧
      ∀ p : ENNReal, 2 < p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ k : ℕ, 1 ≤ k → ∀ i : Fin (size k),
          c*(k : ℝ)^(exponent n p) ≤ harmonicNorm (b k i) p ∧
          harmonicNorm (b k i) p ≤ C*(k : ℝ)^(exponent n p) := by
  sorry

