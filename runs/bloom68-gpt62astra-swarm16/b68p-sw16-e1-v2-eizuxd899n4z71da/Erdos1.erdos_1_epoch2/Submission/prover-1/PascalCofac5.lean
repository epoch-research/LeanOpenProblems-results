import FormalConjecturesUtil

/-! # Adjoining the sum of the rows of a square integer matrix -/

namespace Pascal5

open scoped BigOperators Matrix

variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)

/-- Adjoin the sum of all rows as row zero, leaving the original rows in order. -/
def appendSum : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Matrix.of (Fin.cons (∑ i, B i) B)

@[simp] theorem appendSum_zero : appendSum B 0 = ∑ i, B i := rfl

@[simp] theorem appendSum_succ (i : Fin n) : appendSum B i.succ = B i := rfl

@[simp] theorem appendSum_mulVec_zero (z : Fin n → ℤ) :
    (appendSum B *ᵥ z) 0 = ∑ i, (B *ᵥ z) i :=
  sum_dotProduct Finset.univ B z

@[simp] theorem appendSum_mulVec_succ (z : Fin n → ℤ) (i : Fin n) :
    (appendSum B *ᵥ z) i.succ = (B *ᵥ z) i := rfl

/-- Deleting any one row from `appendSum B` recovers the determinant of `B` up to sign. -/
theorem natAbs_det_minor_appendSum (i : Fin (n + 1)) :
    ((appendSum B).submatrix i.succAbove id).det.natAbs = B.det.natAbs := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    let M := (appendSum B).submatrix i.succ.succAbove id
    -- Rotate the sum row into the vacant position of row `i`.
    have hperm : M.submatrix i.cycleRange id = B.updateRow i (∑ r, B r) := by
      ext j k
      simp only [M, Matrix.submatrix_apply, Fin.succAbove_cycleRange, id_eq]
      by_cases h : j = i
      · subst j
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne h)]
        simp [Matrix.updateRow_ne h]
    have hdet : (B.updateRow i (∑ r, B r)).det = B.det := by
      simpa only [one_smul] using B.det_updateRow_sum i (fun _ ↦ 1)
    have he := congrArg Matrix.det hperm
    rw [Matrix.det_permute, hdet] at he
    simpa only [Int.cast_id, Int.natAbs_mul, Int.units_natAbs, one_mul] using
      congrArg Int.natAbs he

end Pascal5
