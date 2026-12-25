/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Fixed-length progression thresholds in random sumsets

This is the statement a reader audits. It is `Prove2MeRandomSumsetAP.fixed_lengths` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/random-sumset-progressions/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeRandomSumsetAP.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeRandomSumsetAP/fixed_lengths.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeRandomSumsetAP: copied, `import` lines removed ----
section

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

end

open Filter

open Prove2MeRandomSumsetAP

theorem Prove2MeRandomSumsetAP.fixed_lengths (k : ℕ) (hk : 4 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, N.Prime → ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |miss N k q - threshold N k q| < ε := by
  sorry

