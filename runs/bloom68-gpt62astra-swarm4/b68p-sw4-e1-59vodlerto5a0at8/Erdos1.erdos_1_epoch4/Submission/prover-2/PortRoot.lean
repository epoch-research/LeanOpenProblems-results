import Submission.PortDefs

/-! # Restricting a port device to the sum-zero lattice

In the basis `e_j - e_last` of the root lattice the input restriction preserves
admissibility. Its maximal minors all have magnitude `R.det / s`, where `s` is
the common column sum of `R` and both quantities are positive.
-/

namespace Erdos1.Port
open scoped BigOperators Matrix

/-- Every nonzero integer input to the rectangular matrix has some image
coordinate of magnitude at least one. -/
abbrev RectAdmissible {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℚ) : Prop :=
  ∀ z : κ → ℤ, (∀ i, |(B *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0

variable {d : ℕ} {R : Matrix (Fin (d+1)) (Fin (d+1)) ℚ} {s : ℚ}

/-- Columns of `R` expressed on the root basis `e_j - e_last`. -/
def rootMatrix (R : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) : Matrix (Fin (d+1)) (Fin d) ℚ :=
  fun i j => R i j.castSucc - R i (Fin.last d)

theorem rootMatrix_admissible (hR : Admissible R) : RectAdmissible (rootMatrix R) := by
  intro z hz
  let y : Fin (d+1) → ℤ := Fin.lastCases (-∑ j, z j) z
  have h (i : Fin (d+1)) : (R *ᵥ fun j => (y j : ℚ)) i =
      (rootMatrix R *ᵥ fun j => (z j : ℚ)) i := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc]
    simp only [y, Fin.lastCases_castSucc, Fin.lastCases_last, Int.cast_neg, Int.cast_sum,
      rootMatrix, Matrix.mulVec_apply_eq_sum, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hy := hR y (fun i => (h i).symm ▸ hz i)
  funext j
  simpa [y] using congrFun hy j.castSucc

theorem rootMatrix_colSum_zero (hc : ColSum R s) (j : Fin d) : ∑ i, rootMatrix R i j = 0 := by
  simp only [rootMatrix, Finset.sum_sub_distrib, hc, sub_self]

/-- Subtracting the last column from each other column preserves the square
determinant. The column-sum expansion then isolates the requested minor. -/
theorem rootMatrix_minor_abs (hc : ColSum R s) (hs : 0 < s) (hp : 0 < R.det) (i : Fin (d+1)) :
    |((rootMatrix R).submatrix i.succAbove id).det| = R.det / s := by
  let c (j : Fin (d+1)) : ℚ := if j = Fin.last d then 0 else -1
  let T : Matrix (Fin (d+1)) (Fin (d+1)) ℚ := fun a j => R a j + c j * R a (Fin.last d)
  have hT : T.det = R.det := by
    rw [← Matrix.det_transpose T, ← Matrix.det_transpose R]
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c (Fin.last d) (by simp [c])
    intro a j; rfl
  have hcol (j : Fin (d+1)) (hj : j ≠ Fin.last d) : ∑ a, T a j = 0 := by
    simp only [T, c, if_neg hj, neg_one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, hc,
      add_neg_cancel]
  have hlast : ∑ a, T a (Fin.last d) = s := by simpa [T, c] using hc (Fin.last d)
  have hmin : T.submatrix i.succAbove (Fin.last d).succAbove = (rootMatrix R).submatrix i.succAbove id := by
    rw [Fin.succAbove_last]
    ext a j
    change T (i.succAbove a) j.castSucc = rootMatrix R (i.succAbove a) j
    simp [T, rootMatrix, c, Fin.castSucc_ne_last, sub_eq_add_neg]
  have he := Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det T i (Fin.last d) hcol
  rw [hT, hlast, hmin] at he
  have ha := congrArg abs he
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp, abs_of_pos hs] at ha
  exact (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans ha.symm)

end Erdos1.Port
