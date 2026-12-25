/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeDivisorSumPreimages.dominant_family_density

/-!
# Proved: Natural density of the two dominant primes

Restates the theorem of `Challenge/Prove2MeDivisorSumPreimages/dominant_family_density.lean` (this module does not import it) and proves it
with `Prove2MeDivisorSumPreimages.dominant_family_density_proof`.
-/

public section

open Prove2MeDivisorSumPreimages

open scoped BigOperators

theorem Prove2MeDivisorSumPreimages.dominant_family_density :
    Density {n | Dominant n} ((Real.log 2)^2) := by
  exact Prove2MeDivisorSumPreimages.dominant_family_density_proof

