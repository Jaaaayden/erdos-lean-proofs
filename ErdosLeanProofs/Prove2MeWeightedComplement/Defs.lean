/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeWeightedComplement` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeWeightedComplement: copied, `import` lines removed ----
section

namespace Prove2MeWeightedComplement

noncomputable def complement {n : ℕ} (w : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => if i = j then 0 else 1-w i j

noncomputable def algebraicConnectivity {n : ℕ} (w : Fin n → Fin n → ℝ) : ℝ :=
  sInf {r | ∃ u : Fin n → ℝ, (∑ i, u i) = 0 ∧ (∑ i, (u i)^2) = 1 ∧
    r = (∑ i, ∑ j, w i j * (u i-u j)^2) / 2}

def SpectrallyExtreme {n : ℕ} (w : Fin n → Fin n → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < w i j ∧ w i j < 1 ∧
    ∀ k, k ≠ i → k ≠ j → w i k = 0 ∧ w j k = 1

end Prove2MeWeightedComplement

end
