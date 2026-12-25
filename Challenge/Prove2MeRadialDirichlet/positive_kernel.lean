/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Strict positivity for all positive radii and the continuous value at zero

This is the statement a reader audits. It is `Prove2MeRadialDirichlet.positive_kernel` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/roos-seiringer-kernel/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeRadialDirichlet.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeRadialDirichlet/positive_kernel.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open Prove2MeRadialDirichlet

open scoped BigOperators

theorem Prove2MeRadialDirichlet.positive_kernel  :
    (∀ x : ℝ, 0 < x → 0 < radialKernel x) ∧
    Filter.Tendsto radialKernel (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

