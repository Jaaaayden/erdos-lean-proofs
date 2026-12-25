/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeLiTinyGrowth` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeLiTinyGrowth: copied, `import` lines removed ----
section

namespace Prove2MeLiTinyGrowth

noncomputable def analyticFactor (z : ℂ) : ℂ :=
  if z = 0 then 1 else (z/(1-z)) * riemannZeta ((1-z)⁻¹)

noncomputable def tiny (n : ℕ) : ℂ :=
  (n : ℂ) * iteratedDeriv n (fun z => Complex.log (analyticFactor z)) 0 /
    (n.factorial : ℂ)

end Prove2MeLiTinyGrowth

end
