/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Infinitely many distinct values in the right half-plane

This is the statement a reader audits. It is `Prove2MeDArcaisDistinctZeros.infinitely_many_distinct_zeros` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/darcais-distinct-right-half-plane-zeros/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeDArcaisDistinctZeros.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeDArcaisDistinctZeros/infinitely_many_distinct_zeros.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- Lean names the small proofs inside a definition or statement after the module they are in.
-- This gives them public names instead, so that Comparator sees the same names in every copy.
set_option backward.proofsInPublic true

-- ---- Definitions.Def_Prove2MeDArcaisDistinctZeros: copied, `import` lines removed ----
section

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

end

open Prove2MeDArcaisDistinctZeros

open scoped BigOperators

theorem Prove2MeDArcaisDistinctZeros.infinitely_many_distinct_zeros :
    {w : ℂ | 0 < w.re ∧ ∃ n : ℕ, 0<n ∧ value w n=0}.Infinite := by
  sorry

