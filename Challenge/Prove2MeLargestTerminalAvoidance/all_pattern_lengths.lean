/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Largest-terminal asymptotic for every fixed length

This is the statement a reader audits. It is `Prove2MeLargestTerminalAvoidance.all_pattern_lengths` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/pantone-bona-asymptotic/all-pattern-lengths.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeLargestTerminalAvoidance.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeLargestTerminalAvoidance/all_pattern_lengths.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeLargestTerminalAvoidance: copied, `import` lines removed ----
section

namespace Prove2MeLargestTerminalAvoidance

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Allowed {n : ℕ} (p : Perm n) (prefixLength lastRank : ℕ) : Prop :=
  ∀ pos : Fin (prefixLength+1) ↪o Fin n,
    StrictMono (fun i : Fin prefixLength => p (pos i.castSucc)) →
    (Finset.univ.filter (fun i : Fin (prefixLength+1) =>
      p (pos i) < p (pos (Fin.last prefixLength)))).card + 1 = lastRank

noncomputable def avoidanceCount (n prefixLength lastRank : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n => Allowed p prefixLength lastRank)).card

noncomputable def scale (c b a : ℝ) (n : ℕ) : ℝ :=
  c*b^n*(n:ℝ)^(-a)

noncomputable def increasingAvoidance (n d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n =>
    ¬ ∃ pos : Fin (d+1) ↪o Fin n, StrictMono (fun i => p (pos i)))).card

noncomputable def extendedScale (d n : ℕ) : ℝ :=
  let square := (d : ℝ)^2
  (increasingAvoidance n d : ℝ) * ((square+1)/square)^n *
    (square/(square+1))^((1-square)/2) * ((d : ℝ)/((d : ℝ)+1))^d

end Prove2MeLargestTerminalAvoidance

end

open Prove2MeLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) (d+2) : ℝ) / extendedScale d n)
      Filter.atTop (nhds 1) := by
  sorry

