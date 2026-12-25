/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeRadialDirichlet` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeRadialDirichlet: copied, `import` lines removed ----
section

namespace Prove2MeRadialDirichlet

noncomputable def arccoth (k : ℝ) : ℝ := Real.log ((k+1)/(k-1))/2

noncomputable def J (x : ℝ) : ℝ :=
  ∫ k in Set.Ioi (1 : ℝ), (Real.sin (x*k))^2 / k * arccoth k

noncomputable def Si (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, Real.sin t / t

noncomputable def Cin (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, (1-Real.cos t) / t

noncomputable def radialKernel (x : ℝ) : ℝ :=
  4*J x/(Real.pi*x) - 2*(Real.sin x)^2/(Real.pi*x) -
    2*(Real.sin x)^2/x^2 + 4*Real.sin x/(Real.pi*x^2) *
      (Real.sin x*Si (2*x) - Real.cos x*Cin (2*x))

end Prove2MeRadialDirichlet

end
