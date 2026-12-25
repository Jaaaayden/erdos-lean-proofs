import Mathlib

namespace Prove2MeDArcaisDistinctZeros

open scoped BigOperators

noncomputable def value (x : ℂ) (n : ℕ) : ℂ := by
  classical
  exact Nat.strongRecOn n (fun m prev =>
    if h : m=0 then 1 else x/(m : ℂ)*∑ k : Fin m,
      prev (m-1-k.val) (by omega) *
        (∑ d ∈ (k.val+1).divisors, (d : ℂ)))

noncomputable def lowerDensity (S : Set ℕ) : ℝ := by
  classical
  exact Filter.liminf (fun N : ℕ =>
    (((Finset.range N).filter (· ∈ S)).card : ℝ)/(N : ℝ)) Filter.atTop

end Prove2MeDArcaisDistinctZeros
