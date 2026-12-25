/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeWangYangXiFixedIndexOscillation` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeWangYangXiFixedIndexOscillation: copied, `import` lines removed ----
section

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

end
