/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos413.bigOmega_largest_barrier_lt_100k

/-!
# Proved: Erdős Problem 413: the largest Ω-barrier below 10⁵ is 99840

Restates the theorem of `Challenge/Erdos413/bigOmega_largest_barrier_lt_100k.lean` (this module does not import it) and proves it
with `Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k_proof`.
-/

public section

open ArithmeticFunction
open scoped omega Omega
namespace Erdos413

/-- Selfridge computed that the largest `Ω`-barrier below `10^5` is `99840`. -/
theorem erdos_413.variants.bigOmega_largest_barrier_lt_100k :
    IsGreatest {n : ℕ | n < 10 ^ 5 ∧ IsBarrier (fun m => Ω m) n} 99840 := by
  apply erdos_413.variants.bigOmega_largest_barrier_lt_100k_proof <;> assumption

end Erdos413
