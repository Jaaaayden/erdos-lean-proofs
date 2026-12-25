/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Linear recourse at a fixed tolerance on bipartite subcubic inputs

This is the statement a reader audits. It is `Prove2MeStableDominationThreshold.subcubic_barrier` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/de-berg-sadhukhan-spieksma-stable-domination-threshold/subcubic-barrier.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeStableDominationThreshold.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeStableDominationThreshold/subcubic_barrier.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeStableDominationThreshold: copied, `import` lines removed ----
section

namespace Prove2MeStableDominationThreshold

abbrev Strategy := (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n)

def Dominates {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

noncomputable def optimum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset (Fin n), Dominates G D ∧ D.card=k}

noncomputable def earlierNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ℕ := by
  classical
  exact (Finset.univ.filter (fun u : Fin n => u<v ∧ G.Adj v u)).card

noncomputable def arrivalDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (earlierNeighbors G)

def previous {n : ℕ} (G : SimpleGraph (Fin (n+1))) : SimpleGraph (Fin n) :=
  G.comap Fin.castSucc

def lift {n : ℕ} (D : Finset (Fin n)) : Finset (Fin (n+1)) :=
  D.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩

def recourse (S : Strategy) {n : ℕ} (G : SimpleGraph (Fin (n+1))) : ℕ :=
  let old := lift (S n (previous G))
  let new := S (n+1) G
  (old \ new).card+(new \ old).card

def BoundedDegree {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ v, (G.neighborSet v).ncard ≤ d

def Approximates (S : Strategy) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ n (G : SimpleGraph (Fin n)), BoundedDegree G d →
    Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ (1+ε)*optimum G

end Prove2MeStableDominationThreshold

end

open Prove2MeStableDominationThreshold

open scoped BigOperators

theorem Prove2MeStableDominationThreshold.subcubic_barrier :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ S : Strategy,
      (∀ n (G : SimpleGraph (Fin n)), BoundedDegree G 3 → G.IsBipartite →
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ (1+ε)*optimum G) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n+1 ∧ ∃ G : SimpleGraph (Fin (n+1)),
        BoundedDegree G 3 ∧ G.IsBipartite ∧ c*((n+1 : ℕ) : ℝ) ≤ (recourse S G : ℝ) := by
  sorry

