/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeProjectiveRigidity.projective_equivalence

/-!
# Proved: Projectivity from equality of all finite order-type laws

Restates the theorem of `Challenge/Prove2MeProjectiveRigidity/projective_equivalence.lean` (this module does not import it) and proves it
with `Prove2MeProjectiveRigidity.projective_equivalence_proof`.
-/

public section

open Prove2MeProjectiveRigidity

open scoped BigOperators

theorem Prove2MeProjectiveRigidity.projective_equivalence (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : LineNull μ) (hν : LineNull ν)
    (horder : ∀ n, orientationLaw μ n = orientationLaw ν n)
    (hdim : 1 < dimH (support μ)) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
      μ {p | (A.mulVec (liftPoint p)) 2 = 0} = 0 ∧
      MeasureTheory.Measure.map (project A) μ = ν := by
  exact Prove2MeProjectiveRigidity.projective_equivalence_proof μ ν hμ hν horder hdim

