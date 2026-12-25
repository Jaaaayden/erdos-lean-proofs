import Mathlib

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
