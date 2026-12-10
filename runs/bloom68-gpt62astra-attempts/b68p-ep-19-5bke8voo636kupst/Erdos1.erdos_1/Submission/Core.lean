import FormalConjecturesUtil

/-! # Separation properties for the lattice construction -/

namespace E1

open Matrix
open scoped BigOperators Matrix

/-- A rational linear transformation that separates the zero-sum integer lattice. -/
structure Good {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℚ) (s : ℚ) : Prop where
  spos : 0 < s
  dpos : 0 < Q.det
  colsum : ∀ j, (∑ i, Q i j) = s
  sep : ∀ z : ι → ℤ, (∑ i, z i) = 0 →
    (∀ i, |(Q *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0

/-- Each coordinate is augmented by half its predecessor, around an odd cycle. -/
def cycleQ (k : ℕ) : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℚ :=
  1 + Matrix.of (fun i j => if finRotate _ j = i then (1/2 : ℚ) else 0)

/-- The rows of an integral normal cannot have a short integer relation. -/
def NoShort {ι : Type*} [Fintype ι] (a : ι → ℤ) (B : ℕ) : Prop :=
  ∀ z : ι → ℤ, (∑ i, a i * z i) = 0 → (∀ i, |z i| < (B : ℤ)) → z = 0

end E1
