import Submission.AuxDefs

namespace DSS.OddCycle

open Matrix

/-- The identity plus one half of the cyclic shift to the next coordinate. -/
def matrix (b : ℕ) : Matrix (Fin b) (Fin b) ℚ := of fun i j ↦
  (if i = j then 1 else 0) + (if finRotate b i = j then 1/2 else 0)

theorem mulVec_apply {b : ℕ} (u : Fin b → ℚ) (i : Fin b) :
    (matrix b *ᵥ u) i = u i + u (finRotate b i) / 2 := by
  simp [matrix, mulVec, dotProduct, add_mul, ite_mul, Finset.sum_add_distrib, div_eq_inv_mul]

theorem colSum (b : ℕ) : ColSum (matrix b) (3/2) := by
  intro j
  simp only [matrix, of_apply, Finset.sum_add_distrib, ← Equiv.eq_symm_apply]
  norm_num

theorem rotate_castSucc {m : ℕ} (i : Fin m) : finRotate (m+1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

-- These are the two minors in the expansion along the first column.
private theorem entry_succ {m : ℕ} (i j : Fin m) :
    matrix (m+1) i.succ j.succ = (if i = j then 1 else 0) +
      (if i.val + 1 = j.val then 1/2 else 0) := by
  have he : finRotate (m+1) i.succ = j.succ ↔ i.succ = j.castSucc := by
    rw [← rotate_castSucc j, Equiv.apply_eq_iff_eq]
  simp only [matrix, of_apply, Fin.succ_inj, he]
  simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]

private theorem entry_castSucc {m : ℕ} (i j : Fin m) :
    matrix (m+1) i.castSucc j.succ = (if i.val = j.val + 1 then 1 else 0) +
      (if i = j then 1/2 else 0) := by
  simp only [matrix, of_apply, rotate_castSucc, Fin.succ_inj]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]

private theorem det_skip_first (m : ℕ) :
    ((matrix (m+1)).submatrix Fin.succ Fin.succ).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [entry_succ]
  · intro i j h
    change j < i at h
    have h' : i.val + 1 ≠ j.val := by omega
    simp [entry_succ, ne_of_gt h, h']

private theorem det_skip_last (m : ℕ) :
    ((matrix (m+1)).submatrix Fin.castSucc Fin.succ).det = (1/2)^m := by
  rw [det_of_isLowerTriangular]
  · simp [entry_castSucc]
  · intro i j h
    change i < j at h
    have h' : i.val ≠ j.val + 1 := by omega
    simp [entry_castSucc, ne_of_lt h, h']

/-- In column zero the identity contributes at zero and the shift at the last row.
Deleting those rows gives triangular matrices with diagonals `1` and `1/2`. -/
theorem det_succ (m : ℕ) :
    (matrix (m+1)).det = 1 + (-1:ℚ)^m * (1/2)^(m+1) := by
  have col (i : Fin (m+1)) : matrix (m+1) i 0 = (if i = 0 then 1 else 0) +
      (if i = Fin.last m then 1/2 else 0) := by
    have he : finRotate (m+1) i = 0 ↔ i = Fin.last m := by
      rw [← finRotate_last, Equiv.apply_eq_iff_eq]
    simp only [matrix, of_apply, he]
  rw [Matrix.det_succ_column_zero]
  simp_rw [col, mul_add, add_mul]
  rw [Finset.sum_add_distrib]
  simp [mul_ite, ite_mul, det_skip_first, det_skip_last, pow_succ]
  ring

end DSS.OddCycle
