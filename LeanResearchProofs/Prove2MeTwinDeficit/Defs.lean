/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeTwinDeficit` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeTwinDeficit: copied, `import` lines removed ----
section

namespace Prove2MeTwinDeficit

open scoped Classical

noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card

def turan (r n : ℕ) : ℕ :=
  n.choose 2 - ((n % r) * (n / r + 1).choose 2 +
    (r - n % r) * (n / r).choose 2)

def eligible {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.CliqueFree (r + 1) ∧
  (∀ H : SimpleGraph (Fin n), G < H → ¬ H.CliqueFree (r + 1)) ∧
  ∀ x y, (∀ z, G.Adj x z ↔ G.Adj y z) → x = y

noncomputable def cost (r n : ℕ) : ℝ :=
  (n : ℝ) * Real.log n / (if r = 2 then Real.log 2
    else if r = 3 then Real.log 6 / 2 else Real.log ((r : ℝ) - 1))

noncomputable def deficit {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (turan r n : ℝ) - edges G

end Prove2MeTwinDeficit

end
