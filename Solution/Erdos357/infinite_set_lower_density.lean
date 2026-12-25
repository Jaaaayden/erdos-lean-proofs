/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos357.infinite_set_lower_density

/-!
# Proved: Erdős Problem 357: distinct consecutive sums force lower density 0

Restates the theorem of `Challenge/Erdos357/infinite_set_lower_density.lean` (this module does not import it) and proves it
with `Erdos357.erdos_357.variants.infinite_set_lower_density_proof`.
-/

public section

namespace Erdos357
open Filter Asymptotics

/-- Suppose $A$ is an infinite set such that all finite sums of consecutive terms of $A$ are distinct.
Then $A$ has lower density 0. -/
theorem erdos_357.variants.infinite_set_lower_density (A : ℕ → ℕ) (hA : StrictMono A)
    (hA : HasDistinctSums A) : (Set.range A).lowerDensity = 0 := by
  apply erdos_357.variants.infinite_set_lower_density_proof <;> assumption

end Erdos357
