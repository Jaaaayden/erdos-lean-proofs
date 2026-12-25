/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeHasseCoefficients` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeHasseCoefficients: copied, `import` lines removed ----
section

open scoped Classical
open Filter Topology

namespace Prove2MeHasseCoefficients

open Polynomial

noncomputable def family {K : Type*} [Field K] (u : K) : Polynomial (Polynomial K) :=
  let a := C (10+5*u)
  let b := C (-10-6*u)
  let c := C (3+u)
  let d := C (-(827+529*u)/4)
  let e := C (816+544*u)
  let f := C (-(4597+2943*u)/2)
  let g := C (9214+5882*u)
  let t : Polynomial K := X
  (X+C (a*t+b)) * (X+C (b*t+a)) *
    (X^3 + C (c*(t+1))*X^2 + C (d*(t+1)^2+e*t)*X + C (f*(t+1)^3+g*t*(t+1)))

end Prove2MeHasseCoefficients

end
