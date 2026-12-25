/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MePrescribedPairCongestion.packing_or_cover

/-!
# Proved: Half-integral packing or uniform transversal

Restates the theorem of `Challenge/Prove2MePrescribedPairCongestion/packing_or_cover.lean` (this module does not import it) and proves it
with `Prove2MePrescribedPairCongestion.packing_or_cover_proof`.
-/

public section

open Prove2MePrescribedPairCongestion

open scoped BigOperators

theorem Prove2MePrescribedPairCongestion.packing_or_cover (t : ℕ) (ht : 1 ≤ t) :
  ∃ bound : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (d : Demand n k),
    (∃ I : Fin t ↪ Fin k, ∃ P : ∀ j, Route G d (I j),
      ∀ v : Fin n, congestion P v ≤ 2) ∨
    ∃ S : Finset (Fin n), S.card ≤ bound ∧
      ∀ (i : Fin k) (p : Route G d i), ∃ v ∈ S, v ∈ p.walk.support := by
  exact Prove2MePrescribedPairCongestion.packing_or_cover_proof t ht

