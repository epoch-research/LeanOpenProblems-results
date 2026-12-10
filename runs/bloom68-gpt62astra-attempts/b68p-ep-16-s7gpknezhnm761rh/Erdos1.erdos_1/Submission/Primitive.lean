import Submission.AuxDefs

/-! Unimodular perturbations of balanced integer matrices. -/

namespace DSS

open Matrix

/-- Apply Smith normal form to the image lattice, pulling its basis back to the source. -/
private theorem diagonal_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      IsUnit U.det ∧ IsUnit V.det ∧ A = U * diagonal d * V := by
  classical
  let b := Pi.basisFun ℤ (Fin n)
  let f := A.mulVecLin
  have hf : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero hA
  obtain ⟨u, d, c, hc⟩ := (LinearMap.range f).exists_smith_normal_form_of_rank_eq b
    (LinearMap.finrank_range_of_inj hf)
  let v := c.map (LinearEquiv.ofInjective f hf).symm
  have hv (j : Fin n) : f (v j) = d j • u j := by
    rw [show v j = (LinearEquiv.ofInjective f hf).symm (c j) from rfl,
      LinearEquiv.ofInjective_symm_apply, hc]
  have hm : A * b.toMatrix v = b.toMatrix u * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, b, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    change f (v j) i = u j i * d j
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun (hv j) i
  refine ⟨b.toMatrix u, v.toMatrix b, d, b.isUnit_det u, v.isUnit_det b, ?_⟩
  rw [← hm, Matrix.mul_assoc, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.mul_one]

private theorem bal_mul {n : ℕ} (B V : Matrix (Fin n) (Fin n) ℤ) :
    bal (B * V) = bal B * V := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [bal, Matrix.of_apply, Fin.snoc_last, Matrix.mul_apply, neg_mul, Finset.sum_mul,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  · simp [bal, Matrix.mul_apply]

/-- Change of columns on the first `n` coordinates, fixing the last one. -/
private def rightFrame {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  aug (of fun i j => Fin.snoc (α := fun _ => ℤ) (fun k => V k j) 0 i)
    (fun i => if i = Fin.last n then 1 else 0)

/-- Column zero is the last standard vector; the other columns are the balanced columns of `U`. -/
private def leftFrame {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  of fun i => Fin.cons (α := fun _ => ℤ) (if i = Fin.last n then 1 else 0) (bal U i)

/-- A column supported on the last coordinate contributes only a sign to the minor. -/
private theorem isUnit_det_of_last_col_entry {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (j : Fin (n+1)) (hj : ∀ i, M i j = if i = Fin.last n then 1 else 0)
    (hm : IsUnit (M.submatrix Fin.castSucc j.succAbove).det) : IsUnit M.det := by
  rw [Matrix.det_succ_column M j, Fin.sum_univ_castSucc]
  simpa [hj] using (isUnit_neg_one.pow (n + j.val)).mul hm

private theorem leftFrame_unit {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    IsUnit (leftFrame U).det := by
  apply isUnit_det_of_last_col_entry _ 0 (fun i => by simp [leftFrame])
  have h : (leftFrame U).submatrix Fin.castSucc Fin.succ = U := by
    ext i j
    simp [leftFrame, bal]
  rwa [Fin.succAbove_zero, h]

private theorem rightFrame_unit {n : ℕ} {V : Matrix (Fin n) (Fin n) ℤ} (hV : IsUnit V.det) :
    IsUnit (rightFrame V).det := by
  apply isUnit_det_of_last_col_entry _ (Fin.last n) (fun i => by simp [rightFrame, aug])
  have h : (rightFrame V).submatrix Fin.castSucc Fin.castSucc = V := by
    ext i j
    simp [rightFrame, aug]
  rwa [Fin.succAbove_last, h]

private theorem mul_rightFrame {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℤ)
    (V : Matrix (Fin n) (Fin n) ℤ) : aug B 0 * rightFrame V = aug (B * V) 0 := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, rightFrame, aug]

/-- The diagonal coefficients, placed one step below the diagonal in the larger square. -/
private def shiftDiagonal {n : ℕ} (d : Fin n → ℤ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  aug (of fun i j => if i = j.succ then d j else 0) 0

private theorem leftFrame_mul_shift {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) :
    leftFrame U * shiftDiagonal d = aug (bal (U * diagonal d)) 0 := by
  rw [bal_mul]
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Matrix.mul_apply, shiftDiagonal, aug]
  · rw [Matrix.mul_apply]
    simp [shiftDiagonal, aug, mul_ite, leftFrame]

private theorem shiftDiagonal_zero {n : ℕ} (d : Fin n → ℤ) {i j : Fin (n+1)} (h : i ≤ j) :
    shiftDiagonal d i j = 0 := by
  revert h
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [shiftDiagonal, aug]
  · intro h
    have hne : i ≠ k.succ := (lt_of_le_of_lt h k.castSucc_lt_succ).ne
    simp [shiftDiagonal, aug, hne]

private theorem det_shift_add_one {n : ℕ} (d : Fin n → ℤ) (t : ℤ) :
    (t • shiftDiagonal d + 1).det = 1 := by
  have htri : (t • shiftDiagonal d + 1).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hij.ne,
      shiftDiagonal_zero d hij.le, smul_zero, zero_add]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    shiftDiagonal_zero d (le_refl _), smul_zero, zero_add, Finset.prod_const_one]

/-- A fixed integral perturbation and last column complete the whole pencil to unimodular matrices. -/
theorem primitive_perturbation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    ∃ (E : Matrix (Fin (n+1)) (Fin n) ℤ) (v : Fin (n+1) → ℤ),
      ∀ t : ℤ, IsUnit ((aug (t • bal A + E) v).det) := by
  obtain ⟨U, V, d, hU, hV, hA'⟩ := diagonal_factorization A hA
  have hslope : aug (bal A) 0 = leftFrame U * shiftDiagonal d * rightFrame V := by
    rw [leftFrame_mul_shift, mul_rightFrame, hA', bal_mul _ V]
  -- Transport the constant term (the identity) by the same two changes of basis.
  let T := leftFrame U * rightFrame V
  refine ⟨T.submatrix id Fin.castSucc, T.col (Fin.last n), fun t => ?_⟩
  have ht : aug (t • bal A + T.submatrix id Fin.castSucc) (T.col (Fin.last n)) =
      leftFrame U * (t • shiftDiagonal d + 1) * rightFrame V := by
    calc
      _ = t • aug (bal A) 0 + T := by
        ext i j
        refine Fin.lastCases ?_ (fun j => ?_) j <;>
          simp [aug, Matrix.add_apply, Matrix.smul_apply]
      _ = _ := by
        rw [hslope, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul]
  rw [ht, Matrix.det_mul, Matrix.det_mul, det_shift_add_one, mul_one]
  exact (leftFrame_unit hU).mul (rightFrame_unit hV)

end DSS
