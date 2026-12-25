/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formalpedia (Apache-2.0).
-/
module

public import LeanResearchProofs.DNNProj.lemma_1

/-!
# Proved: Cui–Liang–Sun–Toh, Lemma 1: ℱx is the same for all optimal solutions

Restates the theorem of `Challenge/DNNProj/lemma_1.lean` (this module does not import it) and proves it
with `lemma_1_proof`.
-/

public section

open scoped RealInnerProductSpace

namespace DNNProj

variable {X W Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Lemma 1** (Cui–Liang–Sun–Toh, arXiv:2009.11272v2, p.8). Under the standing assumptions of
§3.1, the value `ℱx` is invariant over `x ∈ SOL_P`: for any `x′, x″ ∈ SOL_P`, `ℱx′ = ℱx″`. -/
theorem lemma_1 (P : LinConvexProblem X W Y) (hP : P.Standing) :
    ∀ x₁ ∈ P.solP, ∀ x₂ ∈ P.solP, P.F x₁ = P.F x₂ := by
  exact lemma_1_proof P hP

end DNNProj
