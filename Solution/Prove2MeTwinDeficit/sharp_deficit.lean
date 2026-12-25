/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeTwinDeficit.sharp_deficit

/-!
# Proved: Sharp Turán deficits for twin-free saturated graphs

Restates the theorem of `Challenge/Prove2MeTwinDeficit/sharp_deficit.lean` (this module does not import it) and proves it
with `Prove2MeTwinDeficit.sharp_deficit_proof`.
-/

public section

open Prove2MeTwinDeficit

theorem Prove2MeTwinDeficit.sharp_deficit (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      (∀ G : SimpleGraph (Fin n), eligible r G →
        cost r n - C * n ≤ deficit r G) ∧
      ∃ G : SimpleGraph (Fin n), eligible r G ∧ deficit r G ≤ cost r n + C * n := by
  exact Prove2MeTwinDeficit.sharp_deficit_proof r hr

