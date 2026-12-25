/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeLargestTerminalAvoidance.all_pattern_lengths

/-!
# Proved: Largest-terminal asymptotic for every fixed length

Restates the theorem of `Challenge/Prove2MeLargestTerminalAvoidance/all_pattern_lengths.lean` (this module does not import it) and proves it
with `Prove2MeLargestTerminalAvoidance.all_pattern_lengths_proof`.
-/

public section

open Prove2MeLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) (d+2) : ℝ) / extendedScale d n)
      Filter.atTop (nhds 1) := by
  exact Prove2MeLargestTerminalAvoidance.all_pattern_lengths_proof d hd

