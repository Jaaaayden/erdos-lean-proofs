/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# A uniform local limit for tableau major index

This is the statement a reader audits. It is `Prove2MeTableauLocal.uniform_bound` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/bks-tableau-local-limit/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeTableauLocal.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeTableauLocal/uniform_bound.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeTableauLocal: copied, `import` lines removed ----
section

open scoped Classical
open Filter Topology

namespace Prove2MeTableauLocal

abbrev Diagram := Finset (ℕ × ℕ)
abbrev Filling (s : Diagram) := Fin s.card ≃ ↥s

noncomputable def tabs (s : Diagram) : Finset (Filling s) :=
  Finset.univ.filter fun f => ∀ i j, (f i).val ≤ (f j).val → i ≤ j

def major {s : Diagram} (f : Filling s) : ℕ :=
  ∑ i : Fin s.card, ∑ j : Fin s.card,
    if j.val = i.val + 1 ∧ (f i).val.1 < (f j).val.1 then i.val + 1 else 0

def straight (s : Diagram) : Prop :=
  ∀ p ∈ s, ∀ q, q ≤ p → q ∈ s

def longest (s : Diagram) : ℕ :=
  s.sup fun p => max (s.filter fun q => q.1 = p.1).card (s.filter fun q => q.2 = p.2).card

noncomputable def avg (s : Diagram) : ℝ :=
  (∑ f ∈ tabs s, (major f : ℝ)) / (tabs s).card

noncomputable def sd (s : Diagram) : ℝ :=
  Real.sqrt ((∑ f ∈ tabs s, ((major f : ℝ) - avg s)^2) / (tabs s).card)

end Prove2MeTableauLocal

end

open scoped Classical
open Filter Topology

open Prove2MeTableauLocal

theorem Prove2MeTableauLocal.uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Diagram, straight s → 0 < sd s → ∀ k : ℤ,
      |((((tabs s).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s).card) -
        Real.exp (-(((k : ℝ) - avg s)^2) / (2 * (sd s)^2)) /
          (Real.sqrt (2 * Real.pi) * sd s)| ≤ C / (sd s * ((s.card - longest s : ℕ) : ℝ)) := by
  sorry

