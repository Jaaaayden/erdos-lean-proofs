/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Bound and equality at the exact maximum matching size

This is the statement a reader audits. It is `Prove2MeBraunBrueggeMatching.sharp_matching_bound` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/braun-bruegge-fixed-matching-facets/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeBraunBrueggeMatching.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeBraunBrueggeMatching/sharp_matching_bound.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeBraunBrueggeMatching: copied, `import` lines removed ----
section

namespace Prove2MeBraunBrueggeMatching

open scoped BigOperators

noncomputable def edgeVector {V : Type*} (u v : V) : V → ℝ := by
  classical
  exact Pi.single u 1 - Pi.single v 1

noncomputable def polytope {V : Type*} (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ {z | ∃ u v, G.Adj u v ∧ z = edgeVector u v}

def IsFacet {V : Type*} (G : SimpleGraph V) (F : Set (V → ℝ)) : Prop :=
  IsExposed ℝ (polytope G) F ∧ F.Nonempty ∧ F ≠ polytope G ∧
    ∀ S : Set (V → ℝ), IsExposed ℝ (polytope G) S →
      S ≠ polytope G → F ⊆ S → F = S

noncomputable def facetCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {F // IsFacet G F}

def Matching {V : Type*} (G : SimpleGraph V) (E : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E, e ∈ G.edgeSet) ∧
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ v ∈ e, v ∉ f

noncomputable def matchingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ E : Finset (Sym2 V), Matching G E ∧ E.card = m}

end Prove2MeBraunBrueggeMatching

end

open Prove2MeBraunBrueggeMatching

open scoped BigOperators

theorem Prove2MeBraunBrueggeMatching.sharp_matching_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (_hG : G.Connected)
    (_hn : 3 ≤ Fintype.card V) :
    let n := Fintype.card V
    let m := matchingNumber G
    let bound := 2^(n-m)+2^m-2
    bound ≤ facetCount G ∧ (bound = facetCount G ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin (n-m)))) := by
  sorry

