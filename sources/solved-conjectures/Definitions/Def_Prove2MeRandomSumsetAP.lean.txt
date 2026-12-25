import Mathlib

open Filter

namespace Prove2MeRandomSumsetAP

def hasProgression (N k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ a d : ZMod N, Function.Injective (fun i : Fin k => a + (i.val : ZMod N) * d) ∧
    ∀ i : Fin k, ∃ x ∈ A, ∃ y ∈ A, (x : ZMod N) + y = a + (i.val : ZMod N) * d

open scoped Classical in
noncomputable def miss (N k : ℕ) (q : ℝ) : ℝ :=
  ∑ A ∈ (Finset.range N).powerset,
    if hasProgression N k A then 0 else q ^ A.card * (1-q) ^ (N-A.card)

noncomputable def threshold (N k : ℕ) (q : ℝ) : ℝ :=
  let c := q * (N : ℝ) ^ ((1 : ℝ)/2 + 1/(k : ℝ))
  Real.exp (-(c ^ (2*k)) / 2 ^ (k+1) - if k = 4 then 2 * c ^ 4 / 3 else 0)

end Prove2MeRandomSumsetAP
