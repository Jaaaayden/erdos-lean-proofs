import Mathlib

namespace Prove2MeLiTinyGrowth

noncomputable def analyticFactor (z : ℂ) : ℂ :=
  if z = 0 then 1 else (z/(1-z)) * riemannZeta ((1-z)⁻¹)

noncomputable def tiny (n : ℕ) : ℂ :=
  (n : ℂ) * iteratedDeriv n (fun z => Complex.log (analyticFactor z)) 0 /
    (n.factorial : ℂ)

end Prove2MeLiTinyGrowth
