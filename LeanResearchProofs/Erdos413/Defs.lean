/-
Copyright 2025 The Formal Conjectures Authors.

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
(FormalConjectures/ErdosProblems/413.lean at commit f606af160664c5a10952e9a957b100a1cd45bbeb); attributes removed.
-/
module

public import Mathlib

/-! Definitions used by the `Erdos413` Challenge files, copied from them verbatim. -/

@[expose] public section

open ArithmeticFunction
open scoped omega Omega
namespace Erdos413

/-- `IsBarrier f n` means `n` is a barrier for the real-valued function `f`,
i.e. `(m : ℝ) + f m ≤ (n : ℝ)` for all `m < n`. -/
def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ m < n, (m : ℝ) + f m ≤ n

end Erdos413
