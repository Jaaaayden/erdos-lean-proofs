/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeSoukupInducedMatchingShortOrders.induced_matching

/-!
# Proved: Every countable edge coloring contains an induced monochromatic infinite matching

Restates the theorem of `Challenge/Prove2MeSoukupInducedMatchingShortOrders/induced_matching.lean` (this module does not import it) and proves it
with `Prove2MeSoukupInducedMatchingShortOrders.induced_matching_proof`.
-/

public section

open Prove2MeSoukupInducedMatchingShortOrders

open scoped BigOperators

theorem Prove2MeSoukupInducedMatchingShortOrders.induced_matching {V : Type*} (G : SimpleGraph V) (hV : Cardinal.mk V=Cardinal.aleph 1)
    (h : Witness G) (b : Bool) (Y : Set V) (hY : Cardinal.aleph0 < Cardinal.mk Y) :
    let H := (factor G b).induce Y
    ∀ c : H.edgeSet → ℕ, MonochromaticInducedMatching H c := by
  exact Prove2MeSoukupInducedMatchingShortOrders.induced_matching_proof G hV h b Y hY

