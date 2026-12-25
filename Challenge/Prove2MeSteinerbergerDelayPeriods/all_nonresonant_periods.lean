/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Smooth counterexamples at every nonresonant period

This is the statement a reader audits. It is `Prove2MeSteinerbergerDelayPeriods.all_nonresonant_periods` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/steinerberger-one-sided-delay-rigidity/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeSteinerbergerDelayPeriods.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeSteinerbergerDelayPeriods/all_nonresonant_periods.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeSteinerbergerDelayPeriods: copied, `import` lines removed ----
section

namespace Prove2MeSteinerbergerDelayPeriods

def Resonant (T : ℝ) : Prop := ∃ m : ℤ, (m : ℝ)*T=1

def OneSided (f : ℝ → ℝ) : Prop :=
  ∀ x, f x < 0 → deriv f (x+1)-f (x+1) = -deriv f (x-1)-f (x-1)

def Sinusoid (f : ℝ → ℝ) : Prop :=
  ∃ c a b ω : ℝ, ∀ x, f x=c+a*Real.cos (ω*x)+b*Real.sin (ω*x)

end Prove2MeSteinerbergerDelayPeriods

end

open Prove2MeSteinerbergerDelayPeriods

open scoped BigOperators

theorem Prove2MeSteinerbergerDelayPeriods.all_nonresonant_periods (T : ℝ) (hT : 0 < T) (hNR : ¬ Resonant T) :
    ∃ f : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧
      IsLeast {s | 0 < s ∧ Function.Periodic f s} T ∧
      (∃ x, f x < 0) ∧ (∃ x, 0 < f x) ∧ (∫ x in (0 : ℝ)..T, f x)=0 ∧
      OneSided f ∧ ¬ Sinusoid f ∧
      Set.ncard {x | x ∈ Set.Ico 0 T ∧ f x=0}=2 ∧
      ∀ x, f x=0 → deriv f x ≠ 0 := by
  sorry

