import Mathlib

/-! Finite subprobability kernels with a reserve for one forbidden real label. -/

namespace ES

/-- The unused mass `m - ∑ x, p x` covers each individual entry. -/
def Cap {V : Type} [Fintype V] (m : ℚ) (p : V → ℚ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) ≤ m ∧ ∀ x, (∑ y, p y) + p x ≤ m

/-- Local gluing problem for two extension slots. -/
def CellLaw (V : Type) [Fintype V] : Prop :=
  ∀ (m : ℚ) (p q : V → ℚ), Cap m p → Cap m q → ∃ j : V → V → ℚ,
    (∀ x, Cap (p x) (j x)) ∧ (∀ y, Cap (q y) (fun x ↦ j x y)) ∧
    (∀ x, j x x = 0) ∧ (∑ x, p x) + (∑ y, q y) - m ≤ ∑ x, ∑ y, j x y

/-- A weight on every history, in chronological order. We only use a finite prefix depth. -/
abbrev Proc (V : Type) := List V → ℚ

def tail {V : Type} (a : Proc V) (x : V) : Proc V := fun l ↦ a (x :: l)

def Valid {V : Type} [Fintype V] : ℕ → Proc V → Prop
  | 0, a => 0 ≤ a []
  | n+1, a => Cap (a []) (fun x ↦ a [x]) ∧ ∀ x, Valid n (tail a x)

def total {V : Type} [Fintype V] : ℕ → Proc V → ℚ
  | 0, a => a []
  | n+1, a => ∑ x, total n (tail a x)

/-- Concatenate two lists of extension slots that start at the same pinned
site. The witness preserves the left prefixes, controls the lost mass and
introduces no shared label on a surviving full history. -/
def JoinLaw (V : Type) [Fintype V] : Prop :=
  ∀ (n l : ℕ) (a b : Proc V), Valid n a → Valid l b → a [] = b [] →
    ∃ c : Proc V, Valid (n+l) c ∧
      (∀ xs : List V, xs.length ≤ n → c xs = a xs) ∧
      total n a + total l b - a [] ≤ total (n+l) c ∧
      ∀ xs ys : List V, xs.length = n → ys.length = l → 0 < c (xs ++ ys) →
        0 < a xs ∧ 0 < b ys ∧ xs.Disjoint ys

end ES
