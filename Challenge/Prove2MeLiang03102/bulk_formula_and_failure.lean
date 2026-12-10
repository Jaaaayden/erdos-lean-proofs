/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit c55315795107a6066f6203446ec8d0b6c2398fc2).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Liang's 0.3102 slice with one heap fixed at two: the losing positions, and period five fails

This is the statement a reader audits. It is `Prove2MeLiang03102.bulk_formula_and_failure` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/c55315795107a6066f6203446ec8d0b6c2398fc2/integrations/prove2me/missions/liang-slice-period/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeLiang03102.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeLiang03102/bulk_formula_and_failure.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeLiang03102: copied, `import` lines removed ----
section

namespace Prove2MeLiang03102

def Allowed (h h' : ℕ) : Prop :=
  (h'=0 ∧ (h=1 ∨ h=2)) ∨ (0 < h' ∧ (h=h'+1 ∨ h=h'+4))

def Step (P Q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ h h' : ℕ, P=l++h::r ∧ Q=l++h'::r ∧ Allowed h h'

def winsUpTo : ℕ → List ℕ → Prop
  | 0, _ => True
  | fuel+1, P => (¬ ∃ Q, Step P Q) ∨ ∃ Q, Step P Q ∧ ¬ winsUpTo fuel Q

def winning (P : List ℕ) : Prop := winsUpTo P.sum P

def DiagonalPeriod (p : ℕ) : Prop :=
  ∃ b : ℕ, ∀ m g : ℕ, b ≤ m → (winning [2,m,m+g] ↔ winning [2,m+p,m+g+p])

def EdgePeriod (p : ℕ) : Prop :=
  ∃ b : ℕ, ∀ g : ℕ, b ≤ g → (winning [2,2,2+g] ↔ winning [2,2,2+g+p])

end Prove2MeLiang03102

end

open Prove2MeLiang03102

open scoped BigOperators

theorem Prove2MeLiang03102.bulk_formula_and_failure :
    (∀ m g : ℕ, 12 ≤ m →
      (¬ winning [2,m,m+g] ↔ (g=2 ∧ (m%4=0 ∨ m%4=1)) ∨ (3 ≤ g ∧ g%5=2))) ∧
    (∀ k : ℕ, 3 ≤ k → ¬ winning [2,4*k+1,4*k+3] ∧ winning [2,4*k+6,4*k+8]) := by
  sorry

