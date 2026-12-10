import FormalConjecturesUtil

/-! # Block diagonal sums of square integer matrices -/

namespace Pascal5

open scoped BigOperators Matrix

variable {n m : ℕ}
variable (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
variable (z : Fin (n + m) → ℤ)

/-- Place `A` and `B` on the diagonal, with `A` occupying the first `n` indices. -/
def beside : Matrix (Fin (n + m)) (Fin (n + m)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

@[simp] theorem det_beside : (beside A B).det = A.det * B.det := by
  rw [beside, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-- Restrict to the first `n` indices. -/
def leftPart : Fin n → ℤ := fun j ↦ z (Fin.castAdd m j)

/-- Restrict to the last `m` indices. -/
def rightPart : Fin m → ℤ := fun j ↦ z (Fin.natAdd n j)

theorem zero_of_parts (hl : leftPart z = 0) (hr : rightPart z = 0) : z = 0 := by
  funext i
  exact Fin.addCases (fun j ↦ congrFun hl j) (fun j ↦ congrFun hr j) i

theorem sum_parts : (∑ i, z i) = (∑ j, leftPart z j) + ∑ j, rightPart z j :=
  Fin.sum_univ_add z

/-- Acting by a block diagonal matrix acts separately on the two parts of a vector. -/
theorem beside_mulVec : beside A B *ᵥ z =
    Sum.elim (A *ᵥ leftPart z) (B *ᵥ rightPart z) ∘ finSumFinEquiv.symm := by
  simp only [beside, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  rfl

@[simp] theorem leftPart_beside_mulVec : leftPart (beside A B *ᵥ z) = A *ᵥ leftPart z := by
  rw [beside_mulVec]
  funext i
  simp [leftPart]

@[simp] theorem rightPart_beside_mulVec : rightPart (beside A B *ᵥ z) = B *ᵥ rightPart z := by
  rw [beside_mulVec]
  funext i
  simp [rightPart]

end Pascal5
