/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Beating the simplex diameter in every dimension at least five

This is the statement a reader audits. It is `Prove2MeSimplexCover.improve_ball_cover` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/simplex-sphere-cover/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeSimplexCover.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeSimplexCover/improve_ball_cover.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open scoped Classical

open Prove2MeSimplexCover

theorem Prove2MeSimplexCover.improve_ball_cover (n : ℕ) (hn : 5 ≤ n) :
    ∃ d : ℝ, 0 ≤ d ∧ d < benchmark n ∧
      ∃ C : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)),
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 → ∃ i, x ∈ C i) ∧
        ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ d := by
  sorry

