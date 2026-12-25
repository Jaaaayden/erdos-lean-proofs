/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import ErdosLeanProofs.Prove2MeDArcaisDistinctZeros.infinitely_many_distinct_zeros

/-!
# Proved: Infinitely many distinct values in the right half-plane

Restates the theorem of `Challenge/Prove2MeDArcaisDistinctZeros/infinitely_many_distinct_zeros.lean` (this module does not import it) and proves it
with `Prove2MeDArcaisDistinctZeros.infinitely_many_distinct_zeros_proof`.
-/

public section

open Prove2MeDArcaisDistinctZeros

open scoped BigOperators

theorem Prove2MeDArcaisDistinctZeros.infinitely_many_distinct_zeros :
    {w : ℂ | 0 < w.re ∧ ∃ n : ℕ, 0<n ∧ value w n=0}.Infinite := by
  exact Prove2MeDArcaisDistinctZeros.infinitely_many_distinct_zeros_proof

