import Mathlib

namespace Prove2MeJointEulerian

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {n k : ℕ} (π : Perm n) (pattern : Fin k → ℕ) : Prop :=
  ∃ pos : Fin k ↪o Fin n, ∀ i j, π (pos i) < π (pos j) ↔ pattern i < pattern j

def AvoidsX {n : ℕ} (π : Perm n) : Prop :=
  ¬ Contains π ![2,1,3,4] ∧ ¬ Contains π ![4,2,1,5,3] ∧ ¬ Contains π ![2,4,1,5,3]

def AvoidsY {n : ℕ} (π : Perm n) : Prop :=
  ¬ Contains π ![2,1,4,3] ∧ ¬ Contains π ![4,2,1,3,5] ∧ ¬ Contains π ![2,4,1,3,5]

noncomputable def steps {n : ℕ} (π : Perm n) (rel : Fin n → Fin n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.2.val = p.1.val+1 ∧ rel (π p.1) (π p.2))).card

noncomputable def countX (n d e : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Perm n)).filter (fun π =>
    AvoidsX π ∧ steps π (· > ·) = d ∧ steps π.symm (· > ·) = e)).card

noncomputable def countY (n d e : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Perm n)).filter (fun π =>
    AvoidsY π ∧ steps π (· < ·) = d ∧ steps π.symm (· < ·) = e)).card

end Prove2MeJointEulerian
