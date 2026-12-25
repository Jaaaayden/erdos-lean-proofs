/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from Formal Conjectures (Apache-2.0).
-/
module

public import LeanResearchProofs.Erdos12.erdos_sarkozy_density_0

/-!
# Proved: Erdős Problem 12: a good set has natural density 0

Restates the theorem of `Challenge/Erdos12/erdos_sarkozy_density_0.lean` (this module does not import it) and proves it
with `Erdos12.erdos_12.variants.erdos_sarkozy_density_0_proof`.
-/

public section

open Filter Set
namespace Erdos12

/--
Erdős and Sárközy proved that such an $A$ must have density 0.
[ErSa70] Erd\H os, P. and Sárk\"ozi, A., On the divisibility properties of sequences of integers.
    Proc. London Math. Soc. (3) (1970), 97-101
-/
theorem erdos_12.variants.erdos_sarkozy_density_0 (A : Set ℕ) (hA : IsGood A) : A.HasDensity 0 := by
  apply erdos_12.variants.erdos_sarkozy_density_0_proof <;> assumption

end Erdos12
