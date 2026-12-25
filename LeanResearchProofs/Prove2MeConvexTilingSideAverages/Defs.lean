/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeConvexTilingSideAverages` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeConvexTilingSideAverages: copied, `import` lines removed ----
section

namespace Prove2MeConvexTilingSideAverages

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def sideCount (K : Set Plane) : ℕ := Nat.card (K.extremePoints ℝ)

structure Tiling (lam mu : ℝ) where
  tiles : ℕ → Set Plane
  compact : ∀ i, IsCompact (tiles i)
  convex : ∀ i, Convex ℝ (tiles i)
  cover : ∀ x : Plane, ∃ i, x ∈ tiles i
  disjointInteriors : ∀ i j, i ≠ j → Disjoint (interior (tiles i)) (interior (tiles j))
  boundedEccentricity : ∀ i, ∃ (a b : Plane) (r : ℝ), lam ≤ r ∧
    Metric.closedBall a r ⊆ tiles i ∧
    tiles i ⊆ Metric.closedBall b (mu * r)

noncomputable def meanSides {lam mu : ℝ} (T : Tiling lam mu) (R : ℝ) : ℝ := by
  classical
  let I := {i : ℕ | T.tiles i ⊆ Metric.closedBall 0 R}
  exact if h : I.Finite then
    (∑ i ∈ h.toFinset, (sideCount (T.tiles i) : ℝ)) / h.toFinset.card
  else 0

end Prove2MeConvexTilingSideAverages

end
