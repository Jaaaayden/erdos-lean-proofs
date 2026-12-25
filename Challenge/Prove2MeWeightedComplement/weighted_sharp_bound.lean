/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Sharp weighted inequality and classification below one

This is the statement a reader audits. It is `Prove2MeWeightedComplement.weighted_sharp_bound` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/weighted-complement-connectivity/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeWeightedComplement.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeWeightedComplement/weighted_sharp_bound.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open Prove2MeWeightedComplement

open scoped BigOperators

theorem Prove2MeWeightedComplement.weighted_sharp_bound (n : ℕ) (hn : 5 ≤ n) (w : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) :
    let x := algebraicConnectivity w
    let y := algebraicConnectivity (complement w)
    let bound := x+y-2*x*y/(n : ℝ)
    1 ≤ bound ∧ (x < 1 → y < 1 → (bound = 1 ↔ SpectrallyExtreme w)) := by
  sorry

