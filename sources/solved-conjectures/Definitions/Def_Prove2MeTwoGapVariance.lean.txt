import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeTwoGapVariance

abbrev Coords := Fin 3 → ℝ × ℝ

def normSq (x : Coords) : ℝ := ∑ i, ((x i).1^2 + (x i).2^2)

noncomputable def form (ρ b t : ℝ) (x : Coords) : ℝ :=
  let s : Fin 3 → ℝ := ![1, Real.sqrt b, Real.sqrt t]
  let u := fun i => s i * (x i).1
  let v := fun i => s i * (ρ * (x i).1 + Real.sqrt (1-ρ^2) * (x i).2)
  (u 0 + u 1) * (v 0 + v 1 + v 2) + u 2 * (v 1 + v 2)

end Prove2MeTwoGapVariance
