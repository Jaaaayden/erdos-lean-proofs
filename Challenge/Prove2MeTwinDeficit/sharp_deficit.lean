/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-!
# Sharp Turán deficits for twin-free saturated graphs

This is the statement a reader audits. It is `Prove2MeTwinDeficit.sharp_deficit` as
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/1dc36524a2f8437779a91262b16cadeaba917b78/integrations/prove2me/missions/tyomkyn-uzzell-twins/goal.lean) states it. The definition modules it uses
(`integrations/prove2me/Definitions/Def_Prove2MeTwinDeficit.lean`) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `Solution/Prove2MeTwinDeficit/sharp_deficit.lean`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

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

open Prove2MeTwinDeficit

theorem Prove2MeTwinDeficit.sharp_deficit (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      (∀ G : SimpleGraph (Fin n), eligible r G →
        cost r n - C * n ≤ deficit r G) ∧
      ∃ G : SimpleGraph (Fin n), eligible r G ∧ deficit r G ≤ cost r n + C * n := by
  sorry

