/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeJointEulerian.joint_equidistribution

/-!
# Proved: Equality of every bivariate Eulerian coefficient

Restates the theorem of `Challenge/Prove2MeJointEulerian/joint_equidistribution.lean` (this module does not import it) and proves it
with `Prove2MeJointEulerian.joint_equidistribution_proof`.
-/

public section

open Prove2MeJointEulerian

open scoped BigOperators

theorem Prove2MeJointEulerian.joint_equidistribution (n d e : ℕ) :
    countX n d e = countY n d e := by
  exact Prove2MeJointEulerian.joint_equidistribution_proof n d e

