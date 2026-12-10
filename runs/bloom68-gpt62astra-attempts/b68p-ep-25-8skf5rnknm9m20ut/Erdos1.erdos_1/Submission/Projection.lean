import Submission.LatticeDefs

/-! Restriction to the sum-zero hyperplane, with the last coordinate omitted. -/

namespace Erdos1.Construction

open Matrix

/-- Subtract the last column from every other column. Their sums become zero.
Deleting the last column and row then gives a basis matrix in coordinates on
the hyperplane. -/
theorem project_matrix {d : ℕ} (B : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) {c : ℚ}
    (hB : CubeOK B) (hBc : ColSum B c) : ∃ M : Matrix (Fin d) (Fin d) ℚ,
    ChartOK M ∧ B.det = c * M.det := by
  let P : Matrix (Fin (d+1)) (Fin (d+1)) ℚ := of fun i j =>
    if j = Fin.last d then B i j else B i j - B i (Fin.last d)
  let M := P.submatrix Fin.castSucc Fin.castSucc
  have hdet : P.det = B.det := by
    rw [← det_transpose P, ← det_transpose B]
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = Fin.last d then 0 else -1)
      (Fin.last d) (by simp)
    intro i j
    by_cases h : i = Fin.last d <;> simp [P, h, sub_eq_add_neg]
  have hcol (j) (hj : j ≠ Fin.last d) : ∑ i, P i j = 0 := by
    simp [P, hj, Finset.sum_sub_distrib, hBc _]
  have hlast : ∑ i, P i (Fin.last d) = c := by simpa [P] using hBc (Fin.last d)
  refine ⟨M, ?_, ?_⟩
  · intro z hz hsum
    -- Lift the integer input to an integer sum-zero vector.
    let w : Fin (d+1) → ℤ := Fin.snoc (α := fun _ => ℤ) z (-(∑ i, z i))
    let y := B *ᵥ fun i => (w i : ℚ)
    have hy (i : Fin (d+1)) : y i = ∑ j : Fin d, P i j.castSucc * (z j : ℚ) := by
      dsimp only [y, mulVec, dotProduct]
      rw [Fin.sum_univ_castSucc]
      simp [P, w, add_mul, Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg]
    have htop (i : Fin d) : y i.castSucc = (M *ᵥ fun i => (z i : ℚ)) i := hy _
    have hzero : ∑ i, y i = 0 := by
      simp only [hy]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol _ (Fin.castSucc_ne_last _), zero_mul, Finset.sum_const_zero]
    have htail : y (Fin.last d) = -(∑ i, (M *ᵥ fun i => (z i : ℚ)) i) := by
      rw [Fin.sum_univ_castSucc] at hzero
      simp only [htop] at hzero
      linarith
    have hw0 := hB w (fun i => Fin.lastCases (motive := fun i => |y i| < 1)
      (by simpa only [htail, abs_neg] using hsum) (fun j => (htop j).symm ▸ hz j) i)
    funext i
    simpa [w] using congrFun hw0 i.castSucc
  · rw [← hdet, det_eq_sum_column_mul_submatrix_succAbove_succAbove_det P (Fin.last d) (Fin.last d) hcol,
      hlast, Fin.succAbove_last, Fin.val_last, (Even.add_self d).neg_one_pow, one_mul]

end Erdos1.Construction
