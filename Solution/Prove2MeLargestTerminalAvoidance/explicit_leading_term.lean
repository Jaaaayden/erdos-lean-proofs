/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeLargestTerminalAvoidance.explicit_leading_term

/-!
# Proved: Exact leading term for the original length-five conjecture

Restates the theorem of `Challenge/Prove2MeLargestTerminalAvoidance/explicit_leading_term.lean` (this module does not import it) and proves it
with `Prove2MeLargestTerminalAvoidance.explicit_leading_term_proof`.
-/

public section

open Prove2MeLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 5 : ℝ) /
      scale (625*Real.sqrt 3/(192*Real.pi)) 10 4 n) Filter.atTop (nhds 1) := by
  exact Prove2MeLargestTerminalAvoidance.explicit_leading_term_proof

