import Mathlib

namespace Prove2MeWangYangXiFixedIndexOscillation

noncomputable def xiGerm (s : ℂ) : ℂ :=
  (1/2 : ℂ)*s*(s-1)*(Real.pi : ℂ)^(-s/2)*Complex.Gamma (s/2)*riemannZeta s

noncomputable def coefficient (n : ℕ) : ℝ :=
  (iteratedDeriv (2*n) xiGerm (1/2 : ℂ)).re*(n.factorial : ℝ)/
    (8*(4 : ℝ)^n*((2*n).factorial : ℝ))

def forward (a : ℕ → ℝ) (n : ℕ) : ℝ := a (n+1)-a n

noncomputable def signedDifference (n r : ℕ) : ℝ :=
  (-1 : ℝ)^r*((forward^[r]) coefficient) n

end Prove2MeWangYangXiFixedIndexOscillation
