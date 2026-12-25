/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos856.erdos_upper

/-!
# Proved: Erdős Problem 856: Erdős's upper bound for lcm-pattern-free harmonic sums

Restates the theorem of `Challenge/Erdos856/erdos_upper.lean` (this module does not import it) and proves it
with `Erdos856.erdos_856.variants.erdos_upper_proof`.
-/

public section

open Filter Asymptotics
namespace Erdos856

/--
Erdős [Er70, p. 127] notes that
$$f_k(N) \ll \frac{\log N}{\log\log N}.$$

The implied constant depends on $k$.
-/
theorem erdos_856.variants.erdos_upper (k : ℕ) (hk : 3 ≤ k) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, f k N ≤ C * (Real.log N / Real.log (Real.log N)) := by
  apply erdos_856.variants.erdos_upper_proof <;> assumption

end Erdos856
