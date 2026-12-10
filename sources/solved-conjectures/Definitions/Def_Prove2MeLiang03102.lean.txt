import Mathlib

namespace Prove2MeLiang03102

def Allowed (h h' : ℕ) : Prop :=
  (h'=0 ∧ (h=1 ∨ h=2)) ∨ (0 < h' ∧ (h=h'+1 ∨ h=h'+4))

def Step (P Q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ h h' : ℕ, P=l++h::r ∧ Q=l++h'::r ∧ Allowed h h'

def winsUpTo : ℕ → List ℕ → Prop
  | 0, _ => True
  | fuel+1, P => (¬ ∃ Q, Step P Q) ∨ ∃ Q, Step P Q ∧ ¬ winsUpTo fuel Q

def winning (P : List ℕ) : Prop := winsUpTo P.sum P

def DiagonalPeriod (p : ℕ) : Prop :=
  ∃ b : ℕ, ∀ m g : ℕ, b ≤ m → (winning [2,m,m+g] ↔ winning [2,m+p,m+g+p])

def EdgePeriod (p : ℕ) : Prop :=
  ∃ b : ℕ, ∀ g : ℕ, b ≤ g → (winning [2,2,2+g] ↔ winning [2,2,2+g+p])

end Prove2MeLiang03102
