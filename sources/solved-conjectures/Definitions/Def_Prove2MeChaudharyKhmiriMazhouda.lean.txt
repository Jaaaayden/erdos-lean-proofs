import Mathlib

namespace Prove2MeChaudharyKhmiriMazhouda

def character (a : ZMod 3) : ℂ := if a=0 then 0 else if a=1 then 1 else -1

noncomputable def completed (s : ℂ) : ℂ :=
  let w := s+8*Complex.I
  (3/(Real.pi : ℂ))^((w+1)/2) *
  Complex.Gamma ((w+1)/2) * ZMod.LFunction character w

noncomputable def logDerivative (s : ℂ) : ℂ := deriv completed s/completed s

noncomputable def liCutoff (n : ℕ) (T : ℝ) : ℂ := by
  classical
  exact ∑' ρ : ℂ, if completed ρ=0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T then
    (analyticOrderNatAt completed ρ : ℂ)*(1-(1-1/ρ)^n) else 0

end Prove2MeChaudharyKhmiriMazhouda
