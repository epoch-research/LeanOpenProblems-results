import Submission.PortDefs

/-!
# Restriction to the sum-zero lattice

`rootMatrix R` represents `R` on the basis `eⱼ - e_last` of the integral
sum-zero lattice. For matrices of constant column sum, its maximal minors
recover `R.det` up to sign and the column sum factor.
-/

namespace Erdos1.Port

open scoped BigOperators Matrix

/-- Rectangular analogue of `Admissible`: only the zero integer vector maps
into the open unit cube. -/
abbrev RectAdmissible {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℚ) : Prop :=
  ∀ z : κ → ℤ, (∀ i, |(B *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0

variable {d : ℕ}

/-- Subtract the last column of `R` from each of the preceding columns. -/
def rootMatrix (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) : Matrix (Fin (d + 1)) (Fin d) ℚ :=
  fun i j => R i j.castSucc - R i (Fin.last d)

@[simp] theorem rootMatrix_apply (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ)
    (i : Fin (d + 1)) (j : Fin d) : rootMatrix R i j = R i j.castSucc - R i (Fin.last d) := rfl

variable {R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ}

/-- Adjoining the negative coordinate sum gives an integral lift of an input to `rootMatrix R`. -/
theorem rootMatrix_admissible (hR : Admissible R) : RectAdmissible (rootMatrix R) := by
  intro z hz
  let w : Fin (d + 1) → ℤ := Fin.snoc z (-∑ j, z j)
  have hw : w = 0 := hR w (by
    intro i
    have he : (R *ᵥ (fun j => (w j : ℚ))) i = (rootMatrix R *ᵥ (fun j => (z j : ℚ))) i := by
      change (∑ j, R i j * (w j : ℚ)) = ∑ j, (R i j.castSucc - R i (Fin.last d)) * (z j : ℚ)
      rw [Fin.sum_univ_castSucc]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last, Int.cast_neg, Int.cast_sum, mul_neg,
        sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sub_eq_add_neg]
    rw [he]
    exact hz i)
  funext j
  simpa [w] using congrFun hw j.castSucc

/-- Signed maximal-minor formula, before taking absolute values or dividing by the column sum. -/
theorem det_eq_rootMatrix_minor {s : ℚ} (hcol : ColSum R s) (i : Fin (d + 1)) :
    R.det = (-1 : ℚ) ^ (i.val + d) * s * ((rootMatrix R).submatrix i.succAbove id).det := by
  -- Keep the last column: the full column operation preserves the determinant.
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := fun k j =>
    if j = Fin.last d then R k j else R k j - R k (Fin.last d)
  have hdet : M.det = R.det := by
    rw [← Matrix.det_transpose M, ← Matrix.det_transpose R]
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun j => if j = Fin.last d then 0 else -1) (Fin.last d) (by simp)
    intro j k
    change M k j = R k j + (if j = Fin.last d then 0 else -1) * R k (Fin.last d)
    by_cases hj : j = Fin.last d <;> simp [M, hj, sub_eq_add_neg]
  -- Only the last column has a possibly nonzero column sum.
  have hzero (j : Fin (d + 1)) (hj : j ≠ Fin.last d) : (∑ k, M k j) = 0 := by
    simp only [M, if_neg hj, Finset.sum_sub_distrib, hcol, sub_self]
  have hlast : (∑ k, M k (Fin.last d)) = s := by simpa [M] using hcol (Fin.last d)
  have hsub : M.submatrix i.succAbove (Fin.last d).succAbove =
      (rootMatrix R).submatrix i.succAbove id := by
    rw [Fin.succAbove_last]
    ext k j
    change M (i.succAbove k) j.castSucc = R (i.succAbove k) j.castSucc - R (i.succAbove k) (Fin.last d)
    exact if_neg (Fin.castSucc_ne_last j)
  have h := Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det M i (Fin.last d) hzero
  simpa only [hdet, hlast, hsub, Fin.val_last] using h

/-- Every maximal minor of `rootMatrix R` has absolute value `R.det / s`. -/
theorem rootMatrix_minor_abs {s : ℚ} (hcol : ColSum R s) (hs : 0 < s) (hD : 0 < R.det)
    (i : Fin (d + 1)) : |((rootMatrix R).submatrix i.succAbove id).det| = R.det / s := by
  apply (eq_div_iff hs.ne').2
  rw [mul_comm]
  simpa only [abs_mul, abs_neg_one_pow, one_mul, abs_of_pos hs, abs_of_pos hD] using
    (congrArg abs (det_eq_rootMatrix_minor hcol i)).symm

/-- Explicit rectangular matrix satisfying both the lattice and the minor conditions.
The construction works for every `d`, in particular whenever `d ≥ 1`. -/
theorem exists_rootMatrix (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) {s D : ℚ}
    (hR : Admissible R) (hcol : ColSum R s) (hs : 0 < s) (hdet : R.det = D) (hD : 0 < D) :
    ∃ B : Matrix (Fin (d + 1)) (Fin d) ℚ,
      (∀ i j, B i j = R i j.castSucc - R i (Fin.last d)) ∧ RectAdmissible B ∧
      ∀ i : Fin (d + 1), |(B.submatrix i.succAbove id).det| = D / s := by
  subst D
  exact ⟨rootMatrix R, rootMatrix_apply R, rootMatrix_admissible hR, rootMatrix_minor_abs hcol hs hD⟩

end Erdos1.Port
