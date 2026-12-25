/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Exact square-grid value with the source parity thresholds

This is the statement a reader audits. It is `Prove2MeFractionalGrid.exact_fractional_value` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/fractional-general-position-square-grids/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeFractionalGrid.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeFractionalGrid/exact_fractional_value.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- ---- Definitions.Def_Prove2MeFractionalGrid: copied, `import` lines removed ----
section

namespace Prove2MeFractionalGrid

abbrev Vertex (n : ℕ) := Fin n × Fin n

def taxicab {n : ℕ} (x y : Vertex n) : ℕ :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val

def grid (n : ℕ) : SimpleGraph (Vertex n) where
  Adj x y := taxicab x y = 1
  symm := ⟨by intro x y h; simpa [taxicab, Nat.dist_comm] using h⟩
  loopless := ⟨by intro x; simp [taxicab]⟩

noncomputable def fractional (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ w : Vertex n → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = r ∧
    ∀ u v (p : (grid n).Walk u v), p.length = taxicab u v →
      (p.support.map w).sum ≤ 2}

noncomputable def checkerboardValue (n s : ℕ) : ℝ :=
  ((n : ℝ)^2 + 1 - 2*(s : ℝ)^2) / ((n : ℝ)-s)

end Prove2MeFractionalGrid

end

open Prove2MeFractionalGrid

open scoped BigOperators

theorem Prove2MeFractionalGrid.exact_fractional_value :
    (∀ n : ℕ, 4 ≤ n → Even n →
      fractional n = (Finset.univ : Finset (Fin (n/2+1))).sup' Finset.univ_nonempty
        (fun t => 2 * ((n : ℝ)^2 - 2*(t.val : ℝ)*(t.val+1)) /
          (2*(n : ℝ)-2*t.val-1))) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n →
      let t := n-1-Nat.sqrt ((n^2-1)/2)
      fractional n = max (checkerboardValue n t) (checkerboardValue n (t+1))) := by
  sorry

