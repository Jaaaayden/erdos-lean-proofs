/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Half-integral packing or uniform transversal

This is the statement a reader audits. It is `Prove2MePrescribedPairCongestion.packing_or_cover` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/chen-parity-free-exact-one-marker/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MePrescribedPairCongestion.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MePrescribedPairCongestion/packing_or_cover.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MePrescribedPairCongestion: copied, `import` lines removed ----
section

namespace Prove2MePrescribedPairCongestion

abbrev Demand (n k : ℕ) := Fin k × Bool ↪ Fin n

structure Route {n k : ℕ} (G : SimpleGraph (Fin n)) (d : Demand n k) (i : Fin k) where
  walk : G.Walk (d (i, false)) (d (i, true))
  simple : walk.IsPath

noncomputable def congestion {n k t : ℕ} {G : SimpleGraph (Fin n)}
    {d : Demand n k} {I : Fin t ↪ Fin k} (P : ∀ j, Route G d (I j)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => v ∈ (P j).walk.support)).card

end Prove2MePrescribedPairCongestion

end

open Prove2MePrescribedPairCongestion

open scoped BigOperators

theorem Prove2MePrescribedPairCongestion.packing_or_cover (t : ℕ) (ht : 1 ≤ t) :
  ∃ bound : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (d : Demand n k),
    (∃ I : Fin t ↪ Fin k, ∃ P : ∀ j, Route G d (I j),
      ∀ v : Fin n, congestion P v ≤ 2) ∨
    ∃ S : Finset (Fin n), S.card ≤ bound ∧
      ∀ (i : Fin k) (p : Route G d i), ∃ v ∈ S, v ∈ p.walk.support := by
  sorry

