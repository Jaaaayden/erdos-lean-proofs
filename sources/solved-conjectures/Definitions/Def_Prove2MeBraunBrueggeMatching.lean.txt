import Mathlib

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
