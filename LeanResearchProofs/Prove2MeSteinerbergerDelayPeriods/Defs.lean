/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeSteinerbergerDelayPeriods` Challenge files: the same text as in them. -/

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
