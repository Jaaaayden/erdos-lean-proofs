import Mathlib

namespace Prove2MeStackSortingPassCount

def accept (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([x], [])
  | y :: remaining =>
      if y < x then
        let (newStack, popped) := accept x remaining
        (newStack, y :: popped)
      else (x :: y :: remaining, [])

def west (input : List ℕ) : List ℕ :=
  let (stack, output) := input.foldl (fun (stack, output) x =>
    let (newStack, popped) := accept x stack
    (newStack, output ++ popped)) ([], [])
  output ++ stack

noncomputable def sortedCount (n passes : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    (west^[passes]) (List.ofFn (fun i => (σ i).val + 1)) = (List.range n).map (· + 1))).card

def countPolynomial (n : ℤ) : ℤ :=
  60*n^5 - 600*n^4 + 506*n^3 + 11241*n^2 - 38369*n + 34236

end Prove2MeStackSortingPassCount
