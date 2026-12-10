import FormalConjecturesUtil

/-! # Short-relation conditions for a lattice and an integer row -/

namespace HaarCube

open Matrix

/-- The only ternary lattice image with ternary coordinate sum is zero. -/
def SlabFree {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) : Prop :=
  ∀ v : ι → ℤ, (∀ i, |(M *ᵥ v) i| ≤ 1) → |∑ i, (M *ᵥ v) i| ≤ 1 → M *ᵥ v = 0

/-- A row detects all bounded signed integer relations. -/
def RowFree {ι : Type*} [Fintype ι] (b : ι → ℤ) (T : ℕ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |z i| < (T : ℤ)) → (∑ i, b i * z i) = 0 → z = 0

end HaarCube
