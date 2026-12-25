import Mathlib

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
