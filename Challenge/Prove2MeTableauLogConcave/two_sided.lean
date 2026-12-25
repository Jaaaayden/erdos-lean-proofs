/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# How often do tableau counts fail log-concavity?

This is the statement a reader audits. It is `Prove2MeTableauLogConcave.two_sided` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/bks-tableau-log-concavity/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeTableauLogConcave.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeTableauLogConcave/two_sided.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeTableauLogConcave: copied, `import` lines removed ----
section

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

end

open scoped Classical
open Filter Topology

open Prove2MeTableauLogConcave

theorem Prove2MeTableauLogConcave.two_sided :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-C * Real.sqrt n) ≤ rate n ∧ rate n ≤ Real.exp (-c * Real.sqrt n) := by
  sorry

