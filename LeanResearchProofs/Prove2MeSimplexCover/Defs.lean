/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeSimplexCover` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeSimplexCover: copied, `import` lines removed ----
section

open scoped Classical

namespace Prove2MeSimplexCover

noncomputable def benchmark (n : ℕ) : ℝ :=
  let r : ℝ := ↑(n / 2)
  let s : ℝ := ↑((n + 1) / 2)
  Real.sqrt (2 + 2 * Real.sqrt (r * s / ((r + 1) * (s + 1))))

end Prove2MeSimplexCover

end
