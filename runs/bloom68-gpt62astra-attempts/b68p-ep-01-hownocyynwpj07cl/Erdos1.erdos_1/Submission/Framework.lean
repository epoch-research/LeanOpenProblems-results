import Mathlib

/-! # Arithmetic frames for the guarded cube construction -/

namespace Guarded

open Matrix

/-- No nonzero integer input maps into the open unit cube. -/
def Good {ι : Type*} [Fintype ι] (M : Matrix ι ι ℚ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |(M *ᵥ fun j => (z j : ℚ)) i| < 1) → z = 0

/-- All column sums vanish except for one distinguished column. -/
def Height {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ) (p : ι) (h : ℚ) : Prop :=
  ∀ j, ∑ i, M i j = if j = p then h else 0

/-- The odd cyclic block: output at `i` is `y i + y (i+1)/2`. -/
def cycleMat (k : ℕ) : Matrix (Fin (2*k+3)) (Fin (2*k+3)) ℚ :=
  1 + (1/2 : ℚ) • (Matrix.of fun i j => if j = i + 1 then (1 : ℚ) else 0)

theorem cycleMat_apply_vec (k : ℕ) (y : Fin (2*k+3) → ℚ) (i : Fin (2*k+3)) :
    (cycleMat k *ᵥ y) i = y i + (1/2 : ℚ) * y (i+1) := by
  rw [cycleMat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp [Matrix.mulVec, dotProduct, ite_mul]

end Guarded
