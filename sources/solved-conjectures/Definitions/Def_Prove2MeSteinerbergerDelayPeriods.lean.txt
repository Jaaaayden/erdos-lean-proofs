import Mathlib

namespace Prove2MeSteinerbergerDelayPeriods

def Resonant (T : ℝ) : Prop := ∃ m : ℤ, (m : ℝ)*T=1

def OneSided (f : ℝ → ℝ) : Prop :=
  ∀ x, f x < 0 → deriv f (x+1)-f (x+1) = -deriv f (x-1)-f (x-1)

def Sinusoid (f : ℝ → ℝ) : Prop :=
  ∃ c a b ω : ℝ, ∀ x, f x=c+a*Real.cos (ω*x)+b*Real.sin (ω*x)

end Prove2MeSteinerbergerDelayPeriods
