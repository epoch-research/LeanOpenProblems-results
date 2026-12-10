import FormalConjecturesUtil

/-! # Maximal minors and saturation of an integer column lattice -/

namespace ErdosOne

open Matrix

private def prefixCol {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℤ) (z : Fin (d+1) → ℤ) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℤ := fun i => Fin.cons (z i) (M i)

private theorem det_prefixCol {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℤ) (z : Fin (d+1) → ℤ) :
    (prefixCol M z).det = ∑ i, ((-1 : ℤ) ^ i.val * (M.submatrix i.succAbove id).det) * z i := by
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ)^i.val * z i * (M.submatrix i.succAbove id).det = _
  ring

private theorem mul_prefixCol {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℤ)
    (U : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (z : Fin (d+1) → ℤ) :
    U * prefixCol M z = prefixCol (U*M) (U.mulVec z) := by
  ext i j
  cases j using Fin.cases <;> rfl

private theorem det_prefixCol_mulVec {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℤ)
    (y : Fin d → ℤ) : (prefixCol M (M.mulVec y)).det = 0 := by
  let Q := prefixCol M (M.mulVec y)
  let x : Fin (d+1) → ℤ := Fin.cons 1 (-y)
  have hz : Q.mulVec x = 0 := by
    ext i
    simp [Q, x, prefixCol, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have h := congrArg Q.adjugate.mulVec hz
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  simpa [Q, x] using congrFun h 0

/-- An integer change of rows making the bottom square minor unimodular ensures
that the signed maximal-cofactor form cuts out exactly the column lattice. -/
theorem saturate_cof {d : ℕ} (W : Matrix (Fin (d+1)) (Fin d) ℤ)
    (U : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (hU : IsUnit U.det)
    (hdet : ((U * W).submatrix Fin.succ id).det = 1)
    (z : Fin (d+1) → ℤ)
    (hz : ∑ i, ((-1 : ℤ) ^ i.val * (W.submatrix i.succAbove id).det) * z i = 0) :
    ∃ y : Fin d → ℤ, W.mulVec y = z := by
  let V := U*W
  let V' := V.submatrix Fin.succ id
  let t := U.mulVec z
  let y := V'.adjugate.mulVec (t ∘ Fin.succ)
  have htail : V'.mulVec y = t ∘ Fin.succ := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    change ((U * W).submatrix Fin.succ id).det • _ = _
    rw [hdet, one_smul]
  have hw : (prefixCol W z).det = 0 := (det_prefixCol W z).trans hz
  have hv : (prefixCol V t).det = 0 := by
    rw [← mul_prefixCol, Matrix.det_mul, hw, mul_zero]
  have hy := det_prefixCol_mulVec V y
  rw [det_prefixCol, Fin.sum_univ_succ] at hv hy
  have htail' (j : Fin d) : (V.mulVec y) j.succ = t j.succ := congrFun htail j
  simp_rw [htail'] at hy
  have h0 : (V.submatrix (0 : Fin (d+1)).succAbove id).det = 1 := by simpa [V] using hdet
  rw [h0] at hv hy
  simp only [Fin.val_zero, pow_zero, mul_one, one_mul] at hv hy
  have hEq : V.mulVec y = t := by
    funext i
    exact Fin.cases (by omega) htail' i
  refine ⟨y, ?_⟩
  change (U * W).mulVec y = U.mulVec z at hEq
  rw [← Matrix.mulVec_mulVec] at hEq
  have hEq' := congrArg U⁻¹.mulVec hEq
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul, Matrix.one_mulVec] using hEq'

end ErdosOne