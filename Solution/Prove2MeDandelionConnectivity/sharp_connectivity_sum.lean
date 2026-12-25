/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Definitions copied from solved-conjectures (MIT).
-/
module

public import LeanResearchProofs.Prove2MeDandelionConnectivity.sharp_connectivity_sum

/-!
# Proved: Dandelion minimum among connected complementary pairs

Restates the theorem of `Challenge/Prove2MeDandelionConnectivity/sharp_connectivity_sum.lean` (this module does not import it) and proves it
with `Prove2MeDandelionConnectivity.sharp_connectivity_sum_proof`.
-/

public section

-- Lean names the small proofs inside a definition or statement after the module they are in.
-- This gives them public names instead, so that Comparator sees the same names in every copy.
set_option backward.proofsInPublic true

open Prove2MeDandelionConnectivity

open scoped BigOperators

theorem Prove2MeDandelionConnectivity.sharp_connectivity_sum (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hC : Gᶜ.Connected) :
    connectivitySum (by omega : 2 ≤ n) (dandelion n) ≤ connectivitySum (by omega : 2 ≤ n) G ∧
    (connectivitySum (by omega : 2 ≤ n) G = connectivitySum (by omega : 2 ≤ n) (dandelion n) ↔
      GeneralizedDandelion G ∨ GeneralizedDandelion Gᶜ) := by
  exact Prove2MeDandelionConnectivity.sharp_connectivity_sum_proof n hn G hG hC

