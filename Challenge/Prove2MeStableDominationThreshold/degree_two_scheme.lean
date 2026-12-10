/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit c55315795107a6066f6203446ec8d0b6c2398fc2).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Dominating set under vertex arrivals at maximum degree two: bounded recourse for every ε

This is the statement a reader audits. It is `Prove2MeStableDominationThreshold.degree_two_scheme` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/c55315795107a6066f6203446ec8d0b6c2398fc2/integrations/prove2me/missions/de-berg-sadhukhan-spieksma-stable-domination-threshold/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeStableDominationThreshold.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeStableDominationThreshold/degree_two_scheme.lean`; Comparator checks that it proves exactly this statement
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

theorem Prove2MeStableDominationThreshold.degree_two_scheme (ε : ℝ) (_hε : 0 < ε) :
    ∃ R : ℕ, ∃ S : Strategy, Approximates S 2 ε ∧
      ∀ n (G : SimpleGraph (Fin (n+1))), BoundedDegree G 2 → recourse S G ≤ R := by
  sorry

