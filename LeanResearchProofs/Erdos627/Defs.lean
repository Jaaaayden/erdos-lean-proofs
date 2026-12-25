/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Statement and definitions copied from Formal Conjectures
(FormalConjectures/ErdosProblems/627.lean at commit f606af160664c5a10952e9a957b100a1cd45bbeb); attributes removed.
-/
module

public import Mathlib

/-! Definitions used by the `Erdos627` Challenge files, copied from them verbatim. -/

@[expose] public section

open Filter SimpleGraph
open scoped Topology Asymptotics
namespace Erdos627

/--
`maxChromaticCliqueRatio n` is $f(n)$, the maximum of $\chi(G)/\omega(G)$ over all graphs $G$ on
$n$ vertices.

A graph on `Fin n` is finite, so its chromatic number (an element of `ℕ∞`) is finite and
`ENat.toNat` returns it. The maximum is taken over the finitely many graphs on `Fin n`, so the
supremum is attained. For $n = 0$ the only graph is empty, with $\chi = \omega = 0$, and the
convention $0 / 0 = 0$ gives $f(0) = 0$; this does not affect any asymptotic statement below.
-/
noncomputable def maxChromaticCliqueRatio (n : ℕ) : ℝ :=
  ⨆ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)

end Erdos627
