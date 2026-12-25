/-
Statement and definitions copied from the Prove2Me missions of solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, integrations/prove2me at commit 1dc36524a2f8437779a91262b16cadeaba917b78).
MIT License, Copyright (c) 2026 Repository contributors; the licence text is in
third_party/solved-conjectures/LICENSE.
-/
module

public import Mathlib

/-! Definitions used by the `Prove2MeBKSPackingCutoff` Challenge files: the same text as in them. -/

@[expose] public section

-- ---- Definitions.Def_Prove2MeBKSPackingCutoff: copied, `import` lines removed ----
section

namespace Prove2MeBKSPackingCutoff

def Admissible {K : ℕ} (P : Equiv.Perm (Fin K)) (step : ℕ) : Prop :=
  0 < step ∧ step < K ∧
  ∀ i j : Fin K, ∀ hi : i.val+step < K, ∀ hj : j.val+step < K,
    P i < P j ↔ P ⟨i.val+step,hi⟩ < P ⟨j.val+step,hj⟩

def HasWindow {K N : ℕ} (P : Equiv.Perm (Fin K)) (w : Equiv.Perm (Fin N)) (offset : ℕ) : Prop :=
  ∀ i j : Fin K, ∃ u v : Fin N, u.val=offset+i.val ∧ v.val=offset+j.val ∧
    (P i < P j ↔ w u < w v)

noncomputable def packCount {K : ℕ} (P : Equiv.Perm (Fin K)) (step k : ℕ) : ℕ :=
  Set.ncard {w : Equiv.Perm (Fin (K+(k-1)*step)) | ∀ j : ℕ, j < k → HasWindow P w (j*step)}

def catalan (j : ℕ) : ℕ := (2*j).choose j/(j+1)

end Prove2MeBKSPackingCutoff

end
