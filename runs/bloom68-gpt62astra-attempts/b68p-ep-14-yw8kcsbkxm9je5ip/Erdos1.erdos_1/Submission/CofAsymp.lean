import Submission.Defs

namespace E1Construction

open scoped Matrix Topology
open Filter

private theorem weight_eq_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (t : ℤ) (i : Fin (d+1)) :
    weight A t i = ((mix A t).updateCol 0 (toSum (Pi.single i 1))).det := by
  change ((mix A t).adjugate *ᵥ toSum (Pi.single i 1)) 0 = _
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]

/-- For `x = 1/t` and `t ≠ 0`, this is the matrix for `weight` with each of its
`d` unreplaced columns divided by `t`. -/
private noncomputable def cofMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (i : Fin (d+1)) (x : ℝ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  (x • (1 : Matrix _ _ ℝ) + (shifted A).map (fun z => (z : ℝ))).updateCol 0
    (fun k => (toSum (Pi.single i 1) k : ℝ))

private theorem abs_det_cofMatrix_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (i : Fin (d+1)) : |(cofMatrix A i 0).det| = |(A.det : ℝ)| := by
  let M := cofMatrix A i 0
  have hfirst : M (Fin.last d) 0 = 1 := by simp [M, cofMatrix, toSum, Pi.single_apply]
  have hrest (j : Fin d) : M (Fin.last d) j.succ = 0 := by simp [M, cofMatrix, shifted]
  have hminor : M.submatrix Fin.castSucc Fin.succ = A.map (fun z => (z : ℝ)) := by
    ext r c
    simp [M, Matrix.submatrix_apply, cofMatrix, shifted]
  have hdet : M.det = (-1 : ℝ) ^ d * (A.det : ℝ) := by
    rw [Matrix.det_succ_row M (Fin.last d), Fin.sum_univ_succ]
    simp [hfirst, hrest, hminor, Int.cast_det]
  change |M.det| = _
  rw [hdet, abs_mul, abs_pow]
  simp

private theorem det_cofMatrix_inv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (i : Fin (d+1)) {t : ℕ} (ht : t ≠ 0) :
    (cofMatrix A i (t : ℝ)⁻¹).det = (weight A (t : ℤ) i : ℝ) / (t : ℝ)^d := by
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  have hscale : (t : ℝ)⁻¹ • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) +
      (shifted A).map (fun z => (z : ℝ)) =
      (t : ℝ)⁻¹ • (mix A (t : ℤ)).map (fun z => (z : ℝ)) := by
    ext r c
    simp only [mix, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]
    simp [Matrix.one_apply, apply_ite, mul_add, ht']
  rw [cofMatrix, hscale, Matrix.det_updateCol_smul_left, weight_eq_det, Int.cast_det,
    Matrix.map_updateCol]
  simp [div_eq_mul_inv, mul_comm, Function.comp_def]

/-- The normalized absolute cofactor weight tends to the absolute determinant of `A`. -/
theorem weight_limit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (i : Fin (d+1)) :
    Filter.Tendsto (fun t : ℕ => |(weight A (t : ℤ) i : ℝ)| / (t : ℝ)^d)
      Filter.atTop (nhds (|(A.det : ℝ)|)) := by
  have hc : Continuous fun x : ℝ => |(cofMatrix A i x).det| := by
    unfold cofMatrix
    fun_prop
  rw [← abs_det_cofMatrix_zero A i]
  refine ((hc.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
  change |(cofMatrix A i (t : ℝ)⁻¹).det| = _
  rw [det_cofMatrix_inv A i ht.ne', abs_div, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ)^d)]

end E1Construction
