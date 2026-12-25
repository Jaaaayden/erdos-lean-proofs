import Mathlib

namespace Prove2MePrescribedPairCongestion

abbrev Demand (n k : ℕ) := Fin k × Bool ↪ Fin n

structure Route {n k : ℕ} (G : SimpleGraph (Fin n)) (d : Demand n k) (i : Fin k) where
  walk : G.Walk (d (i, false)) (d (i, true))
  simple : walk.IsPath

noncomputable def congestion {n k t : ℕ} {G : SimpleGraph (Fin n)}
    {d : Demand n k} {I : Fin t ↪ Fin k} (P : ∀ j, Route G d (I j)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => v ∈ (P j).walk.support)).card

end Prove2MePrescribedPairCongestion
