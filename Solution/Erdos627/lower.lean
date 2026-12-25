/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos627.lower

/-!
# Proved: Erdős Problem 627: Erdős's lower bound for the maximum χ/ω ratio

Restates the theorem of `Challenge/Erdos627/lower.lean` (this module does not import it) and proves it
with `Erdos627.erdos_627.variants.lower_proof`.
-/

public section

open Filter SimpleGraph
open scoped Topology Asymptotics
namespace Erdos627

/--
Erdős [Er67c] proved the lower bound
$$f(n) \geq \left(\frac{1}{4} + o(1)\right) \frac{n}{(\log_2 n)^2}.$$
-/
theorem erdos_627.variants.lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 n ^ 2) ≤ maxChromaticCliqueRatio n := by
  apply erdos_627.variants.lower_proof <;> assumption

end Erdos627
