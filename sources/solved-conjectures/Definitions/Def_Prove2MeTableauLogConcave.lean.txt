import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeTableauLogConcave

abbrev Diagram := Finset (ℕ × ℕ)
abbrev Filling (s : Diagram) := Fin s.card ≃ ↥s

noncomputable def tabs (s : Diagram) : Finset (Filling s) :=
  Finset.univ.filter fun f => ∀ i j, (f i).val ≤ (f j).val → i ≤ j

def major {s : Diagram} (f : Filling s) : ℕ :=
  ∑ i : Fin s.card, ∑ j : Fin s.card,
    if j.val = i.val + 1 ∧ (f i).val.1 < (f j).val.1 then i.val + 1 else 0

def straight (s : Diagram) : Prop :=
  ∀ p ∈ s, ∀ q, q ≤ p → q ∈ s

noncomputable def coeff (s : Diagram) (k : ℕ) : ℕ :=
  ((tabs s).filter fun f => major f = k).card

noncomputable def shapes (n : ℕ) : Finset Diagram :=
  (((Finset.range n ×ˢ Finset.range n).powersetCard n).filter straight)

def fails (s : Diagram) : Prop :=
  ∃ j : ℕ, (coeff s (j+1))^2 < coeff s j * coeff s (j+2)

noncomputable def rate (n : ℕ) : ℝ :=
  (((shapes n).filter fails).card : ℝ) / (shapes n).card

end Prove2MeTableauLogConcave
