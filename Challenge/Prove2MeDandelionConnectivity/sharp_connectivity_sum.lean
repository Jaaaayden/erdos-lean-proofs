/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Dandelion minimum among connected complementary pairs

This is the statement a reader audits. It is `Prove2MeDandelionConnectivity.sharp_connectivity_sum` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/barrett-evans-hall-kempton-dandelion/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeDandelionConnectivity.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeDandelionConnectivity/sharp_connectivity_sum.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

-- Lean names the small proofs inside a definition or statement after the module they are in.
-- This gives them public names instead, so that Comparator sees the same names in every copy.
set_option backward.proofsInPublic true

-- ---- Definitions.Def_Prove2MeDandelionConnectivity: copied, `import` lines removed ----
section

namespace Prove2MeDandelionConnectivity

noncomputable def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  ∑ j : Fin n, adjacency G i j

noncomputable def laplacian {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (degree G) - adjacency G

theorem laplacianHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (laplacian G).IsHermitian := by
  classical
  ext i j
  by_cases hEq : i = j
  · subst j
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, laplacian, adjacency, hEq, Ne.symm hEq, G.adj_comm j i]

noncomputable def algebraicConnectivity {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) : ℝ :=
  (laplacianHermitian G).eigenvalues₀ ⟨n - 2, by simpa using (show n - 2 < n by omega)⟩

noncomputable def connectivitySum {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) : ℝ :=
  algebraicConnectivity hn G + algebraicConnectivity hn Gᶜ

def dandelion (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val = 2 ∧ j.val ≠ 0) ∨ (j.val = 2 ∧ i.val ≠ 0) ∨
    (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
  symm := ⟨by
    intro i j h
    have hne : j ≠ i := Ne.symm h.1
    exact ⟨hne, by tauto⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩

def GeneralizedDandelion {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ l w h : Fin n, l ≠ w ∧ l ≠ h ∧ w ≠ h ∧ ∀ x : Fin n,
    (G.Adj l x ↔ x = w) ∧ (G.Adj w x ↔ x = l ∨ x = h) ∧
    (G.Adj h x ↔ x ≠ h ∧ x ≠ l)

end Prove2MeDandelionConnectivity

end

open Prove2MeDandelionConnectivity

open scoped BigOperators

theorem Prove2MeDandelionConnectivity.sharp_connectivity_sum (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hC : Gᶜ.Connected) :
    connectivitySum (by omega : 2 ≤ n) (dandelion n) ≤ connectivitySum (by omega : 2 ≤ n) G ∧
    (connectivitySum (by omega : 2 ≤ n) G = connectivitySum (by omega : 2 ≤ n) (dandelion n) ↔
      GeneralizedDandelion G ∨ GeneralizedDandelion Gᶜ) := by
  sorry

