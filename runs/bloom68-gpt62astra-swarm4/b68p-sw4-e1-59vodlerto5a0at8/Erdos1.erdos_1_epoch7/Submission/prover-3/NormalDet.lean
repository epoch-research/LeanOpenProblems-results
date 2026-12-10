import FormalConjecturesUtil

/-! # Normal to the image of the integer zero-sum hyperplane -/

namespace Erdos1Aux
open Matrix Finset

/-- If the columns of `Q` sum to `lam`, and a matrix has first column `v` and
remaining columns the differences of the non-first columns of `Q` and its
first column, its determinant satisfies this normalization identity. -/
theorem det_normalized {d : ℕ} {R : Type*} [CommRing R]
    (Q H : Matrix (Fin (d+1)) (Fin (d+1)) R) (lam : R)
    (hcol : ∀ j, ∑ i, Q i j = lam)
    (hHs : ∀ i (j:Fin d), H i j.succ = Q i j.succ - Q i 0) :
    H.det * lam = (∑ i, H i 0) * Q.det := by
  classical
  let S : Matrix (Fin (d+1)) (Fin (d+1)) R := of fun i j =>
    (if i=j then 1 else 0) - (if i=0 ∧ j≠0 then 1 else 0)
  have he (i j) : S i j = (if i=j then 1 else 0) - (if i=0 ∧ j≠0 then 1 else 0) := rfl
  have htri : S.IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    have hi : i ≠ 0 := by intro h; subst i; exact (Fin.not_lt_zero _ hj)
    simp [he, ne_of_gt hj, hi]
  have hs : S.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [he]
  have hz (i) : (Q * S) i 0 = Q i 0 := by
    simp [Matrix.mul_apply, he, mul_ite]
  have hsucc (i) (j:Fin d) : (Q * S) i j.succ = Q i j.succ - Q i 0 := by
    simp [Matrix.mul_apply, he, mul_sub, mul_ite, Finset.sum_sub_distrib]
  have hd (X : Matrix (Fin (d+1)) (Fin (d+1)) R)
      (h : ∀ i (j:Fin d), X i j.succ = Q i j.succ - Q i 0) :
      X.det = (∑ i, X i 0) * (Matrix.of fun i j : Fin d => Q i.succ j.succ - Q i.succ 0).det := by
    have hz (j) (hj : j ≠ (0 : Fin (d+1))) : ∑ i, X i j = 0 := by
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      simp [h, Finset.sum_sub_distrib, hcol]
    have hv := Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det X 0 0 hz
    have heq : X.submatrix (Fin.succAbove 0) (Fin.succAbove 0) =
        Matrix.of (fun i j : Fin d => Q i.succ j.succ - Q i.succ 0) := by ext; simp [h]
    rw [heq] at hv; simpa using hv
  have hdQ := hd _ hsucc
  simp only [Matrix.det_mul, hs, mul_one, hz, hcol] at hdQ
  rw [hd H hHs, hdQ]; ring

end Erdos1Aux
