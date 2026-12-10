import Submission.Net

/-! # Cardinality of the group of a decision network

Opening the feedback edges gives a triangular presentation. The harmonic row
of probabilities records how to restore those edges by a rank-one correction.
-/

namespace Erdos1.Rotor.Net

variable {m : ℕ}

private def unitVecQ (i : Fin m) : Fin m → ℚ := Pi.single i 1

/-- In the open network only a `next` arc has a destination vector. -/
private def nextVec (o : Out m) : Fin m → ℚ := o.val 0 0 unitVecQ

private def hitWeight (o : Out m) : ℚ := o.val 1 0 (fun _ => 0)

private def openPres (D : Net m) : Matrix (Fin m) (Fin m) ℚ := fun j i =>
  ((unitVecQ i - nextVec (D.left i)) + (unitVecQ i - nextVec (D.right i))) j

private theorem nextVec_of_le {o : Out m} {i j : Fin m} (hf : o.Forward i) (hj : j ≤ i) :
    nextVec o j = 0 := by
  cases o with
  | hit | miss => rfl
  | next k => exact Pi.single_eq_of_ne (lt_of_le_of_lt hj (show i < k from hf)).ne _

private theorem det_openPres (D : Net m) : (openPres D).det = (2 : ℚ) ^ m := by
  have entry {i j : Fin m} (hj : j ≤ i) : openPres D j i = unitVecQ i j + unitVecQ i j := by
    simp only [openPres, Pi.add_apply, Pi.sub_apply, nextVec_of_le (D.left_forward i) hj,
      nextVec_of_le (D.right_forward i) hj, sub_zero]
  have htri : (openPres D).IsLowerTriangular := by
    intro j i hji
    change j < i at hji
    simp [entry hji.le, unitVecQ, Pi.single_eq_of_ne hji.ne]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  norm_num [entry le_rfl, unitVecQ]

private theorem val_eq_hit_add_dot (p : Fin m → ℚ) (o : Out m) :
    o.val 1 0 p = hitWeight o + dotProduct p (nextVec o) := by
  cases o <;> simp [Out.val, hitWeight, nextVec, unitVecQ]

/-- Testing an open column with the harmonic row counts its hit arcs. -/
private theorem prob_vecMul_openPres (D : Net m) (i : Fin m) :
    Matrix.vecMul D.prob (openPres D) i = hitWeight (D.left i) + hitWeight (D.right i) := by
  change dotProduct D.prob ((unitVecQ i - nextVec (D.left i)) +
    (unitVecQ i - nextVec (D.right i))) = _
  simp only [dotProduct_add, dotProduct_sub, unitVecQ, dotProduct_single_one]
  have h := D.harmonic i
  rw [val_eq_hit_add_dot D.prob (D.left i), val_eq_hit_add_dot D.prob (D.right i)] at h
  linarith

private theorem cast_unitVec (i j : Fin m) : (unitVec i j : ℚ) = unitVecQ i j := by
  simp only [unitVec, unitVecQ, Pi.single_apply]
  split <;> simp

private theorem cast_dest (D : Net m) (o : Out m) (j : Fin m) :
    (D.dest o j : ℚ) = nextVec o j + unitVecQ D.root j * hitWeight o := by
  cases o <;> simp [dest, nextVec, hitWeight, Out.val, cast_unitVec]

private theorem pres_factor (D : Net m) :
    D.pres.map (fun x : ℤ => (x : ℚ)) =
      (1 - Matrix.vecMulVec (unitVecQ D.root) D.prob) * openPres D := by
  rw [sub_mul, one_mul, Matrix.vecMulVec_mul]
  ext j i
  rw [Matrix.sub_apply, Matrix.vecMulVec_apply, prob_vecMul_openPres]
  simp only [Matrix.map_apply, pres, leftCol, rightCol, openPres, Pi.add_apply, Pi.sub_apply,
    Int.cast_add, Int.cast_sub, cast_unitVec, cast_dest]
  ring

private theorem cast_det_pres (D : Net m) :
    (D.pres.det : ℚ) = (2 : ℚ) ^ m * (1 - D.prob D.root) := by
  rw [Int.cast_det, pres_factor, Matrix.det_mul, det_openPres,
    Matrix.vecMulVec_eq Unit, Matrix.det_one_sub_mul_comm, Matrix.det_unique,
    Matrix.sub_apply, Matrix.one_apply_eq, Matrix.replicateRow_mul_replicateCol_apply,
    unitVecQ, dotProduct_single_one, mul_comm]

private theorem card_eq_natAbs (D : Net m) (hd : D.pres.det ≠ 0) :
    Nat.card D.Group = D.pres.det.natAbs := by
  let f := D.pres.mulVecLin
  let e := LinearEquiv.ofInjective f (Matrix.mulVec_injective_of_det_ne_zero hd)
  have h := Submodule.natAbs_det_equiv (LinearMap.range f) e
  change (LinearMap.det (Matrix.toLin' D.pres)).natAbs = Nat.card D.Group at h
  rw [LinearMap.det_toLin'] at h
  exact h.symm

/-- The index of the closed presentation is the determinant of the open one
scaled by the miss probability at the root. -/
theorem card_group {m : ℕ} (D : Net m) (hp : D.prob D.root < 1) :
    (Nat.card D.Group : ℚ) = (2 : ℚ) ^ m * (1 - D.prob D.root) := by
  have hpos : 0 < (D.pres.det : ℚ) := by
    rw [cast_det_pres]
    exact mul_pos (pow_pos (by norm_num) m) (sub_pos.mpr hp)
  have hd : 0 < D.pres.det := Int.cast_pos.mp hpos
  rw [card_eq_natAbs D hd.ne', Nat.cast_natAbs, abs_of_pos hd, cast_det_pres]

end Erdos1.Rotor.Net
