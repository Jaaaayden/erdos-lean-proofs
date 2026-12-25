/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Coefficient reciprocity in the genus-two family of Bogo and Li

This is the statement a reader audits. It is `Prove2MeHasseCoefficients.cartier_reciprocity` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/bogo-li-pi17-partial-hasse/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeHasseCoefficients.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeHasseCoefficients/cartier_reciprocity.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open scoped Classical
open Filter Topology

open Prove2MeHasseCoefficients

theorem Prove2MeHasseCoefficients.cartier_reciprocity (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h17 : p ≠ 17) {K : Type*} [Field K] [CharP K p]
    (u : K) (hu : u^2 = u + 4) (k : ℕ) :
    let d := 5*((p-1)/2)
    let c := (family u ^ ((p-1)/2)).coeff k
    (∀ j : ℕ, d < j+k → c.coeff j = 0) ∧
    ∀ j : ℕ, j+k ≤ d → c.coeff j = c.coeff (d-k-j) := by
  sorry

