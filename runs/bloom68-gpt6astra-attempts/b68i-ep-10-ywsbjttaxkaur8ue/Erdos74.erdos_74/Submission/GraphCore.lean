import Mathlib

/-! Auxiliary graph notions for the edge-deletion argument. -/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- Adjacency in the cycle with integer labels `0,...,D`. -/
def CycleAdj (D : ℕ) (a b : ℤ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = D) ∨ (b = 0 ∧ a = D)

/-- A homomorphism to the cycle with `D+1` vertices, in integer coordinates. -/
def CycleColorable {V : Type u} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∃ c : V → ℤ, (∀ v, 0 ≤ c v ∧ c v ≤ D) ∧
    ∀ ⦃v w⦄, G.Adj v w → CycleAdj D (c v) (c w)

/-- Every odd closed walk has at least `n` edges. -/
def OddBound {V : Type u} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ (v : V) (w : G.Walk v v), Odd w.length → n ≤ w.length

def InSquare (D : ℕ) (x : ℤ × ℤ) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ D ∧ 0 ≤ x.2 ∧ x.2 ≤ D

def GridAdj (x y : ℤ × ℤ) : Prop :=
  (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) ∨
  (x.2 = y.2 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1))

/-- The square grid with an additional edge between opposite off-diagonal corners. -/
def SquareAdj (D : ℕ) (x y : ℤ × ℤ) : Prop :=
  GridAdj x y ∨
    (x = ((D : ℤ), 0) ∧ y = (0, (D : ℤ))) ∨
    (y = ((D : ℤ), 0) ∧ x = (0, (D : ℤ)))

end Erdos74Proof
