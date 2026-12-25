/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Infinite occurrences of each strict sign at every coefficient index

This is the statement a reader audits. It is `Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/wang-yang/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeWangYangXiFixedIndexOscillation.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeWangYangXiFixedIndexOscillation/fixed_index_oscillation.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open Prove2MeWangYangXiFixedIndexOscillation

open scoped BigOperators

theorem Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation (n : ℕ) :
    {r : ℕ | 0 < signedDifference n r}.Infinite ∧
    {r : ℕ | signedDifference n r < 0}.Infinite := by
  sorry

