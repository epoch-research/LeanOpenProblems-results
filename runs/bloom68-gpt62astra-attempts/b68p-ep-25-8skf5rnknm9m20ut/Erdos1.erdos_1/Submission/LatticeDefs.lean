import Mathlib

/-! Auxiliary conditions for lattices and integer rows in the construction. -/

namespace Erdos1.Construction

open Matrix

/-- The open unit cube contains no nonzero lattice vector. -/
def CubeOK {ι : Type*} [Fintype ι] (B : Matrix ι ι ℚ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |(B *ᵥ fun j => (z j : ℚ)) i| < 1) → z = 0

/-- Constant column sum, so the coordinate sum is scaled by `c`. -/
def ColSum {ι : Type*} [Fintype ι] (B : Matrix ι ι ℚ) (c : ℚ) : Prop :=
  ∀ j, ∑ i, B i j = c

/-- The open unit cube condition for the graph of the negative sum over a lattice. -/
def ChartOK {ι : Type*} [Fintype ι] (T : Matrix ι ι ℚ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |(T *ᵥ fun j => (z j : ℚ)) i| < 1) →
    |∑ i, (T *ᵥ fun j => (z j : ℚ)) i| < 1 → z = 0

/-- The odd cyclic block filter. -/
def cyc (s : ℕ) : Matrix (Fin s) (Fin s) ℚ :=
  1 + (1 / 2 : ℚ) • ((finRotate s)⁻¹).permMatrix ℚ

/-- There is no nonzero integer relation with all coefficients less than `2^k`
in absolute value. -/
def ShortFree {ι : Type*} [Fintype ι] (a : ι → ℤ) (k : ℕ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |z i| < (2 : ℤ)^k) → (∑ i, z i * a i) = 0 → z = 0

end Erdos1.Construction
