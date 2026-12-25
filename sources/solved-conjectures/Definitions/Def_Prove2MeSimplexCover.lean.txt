import Mathlib

open scoped Classical

namespace Prove2MeSimplexCover

noncomputable def benchmark (n : ℕ) : ℝ :=
  let r : ℝ := ↑(n / 2)
  let s : ℝ := ↑((n + 1) / 2)
  Real.sqrt (2 + 2 * Real.sqrt (r * s / ((r + 1) * (s + 1))))

end Prove2MeSimplexCover
