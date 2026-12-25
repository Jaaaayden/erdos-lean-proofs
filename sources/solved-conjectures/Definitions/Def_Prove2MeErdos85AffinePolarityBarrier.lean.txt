import Mathlib

namespace Prove2MeErdos85AffinePolarityBarrier

def polarity (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj p q := p ≠ q ∧ p.2+q.2=p.1*q.1
  symm := ⟨by intro p q h; simpa only [ne_comm, add_comm, mul_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def FourCycleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ x : Fin 4 ↪ V, G.Adj (x 0) (x 1) ∧ G.Adj (x 1) (x 2) ∧
    G.Adj (x 2) (x 3) ∧ G.Adj (x 3) (x 0)

end Prove2MeErdos85AffinePolarityBarrier
