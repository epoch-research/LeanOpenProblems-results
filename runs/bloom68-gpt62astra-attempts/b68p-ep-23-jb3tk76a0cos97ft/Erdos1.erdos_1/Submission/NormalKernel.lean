import Submission.Perturb

namespace HeightConstruction

open Matrix

/-- Embed `T * C` in the top right corner, leaving column zero and the last row empty. -/
private def shiftedBlock {m : ℕ} (C : IMat m) (T : ℤ) : IMat (m+1) :=
  fun i => Fin.cons 0 (fun j => Fin.snoc (α := fun _ => ℤ) (fun k => T * C k j) 0 i)

private theorem det_one_add_shiftedBlock {m : ℕ} (C : IMat m)
    (ht : ∀ i j, j < i → C i j = 0) (T : ℤ) : (1 + shiftedBlock C T).det = 1 := by
  have hz (i j : Fin (m+1)) (h : j ≤ i) : shiftedBlock C T i j = 0 := by
    cases j using Fin.cases with
    | zero => simp [shiftedBlock]
    | succ j =>
      cases i using Fin.lastCases with
      | last => simp [shiftedBlock]
      | cast i => simp [shiftedBlock, ht i j (Fin.succ_le_castSucc_iff.mp h)]
  have hu : (1 + shiftedBlock C T).IsUpperTriangular := by
    intro i j hij
    have h : j < i := hij
    simp [h.ne', hz i j h.le]
  rw [det_of_isUpperTriangular hu]
  simp [hz]

private def undoRows {m : ℕ} (A : IMat (m+1)) : IMat (m+1) :=
  fun i j => undoSum (fun k => A k j) i

/-- Applying `undoSum` to every column just subtracts the top rows from the last. -/
private theorem det_undoRows {m : ℕ} (A : IMat (m+1)) : (undoRows A).det = A.det := by
  let a : Fin (m+1) → ℤ := Fin.snoc (fun _ => -1) 1
  have hu : undoRows A = A.updateRow (Fin.last m) (∑ k, a k • A k) := by
    ext i j
    cases i using Fin.lastCases with
    | last =>
      simp [undoRows, undoSum, Finset.sum_apply, Fin.sum_univ_castSucc, a, sub_eq_add_neg, add_comm]
    | cast i => simp [undoRows, undoSum, Fin.castSucc_ne_last]
  rw [hu, det_updateRow_sum]
  simp [a]

private theorem undoRows_shifted_succ {m : ℕ} (C : IMat m) (T : ℤ) (i : Fin (m+1)) (j : Fin m) :
    undoRows (1 + shiftedBlock C T) i j.succ = pert C T i j := by
  cases i using Fin.lastCases with
  | last =>
    simp [undoRows, undoSum, shiftedBlock, one_apply, pert, homogenize, Finset.sum_add_distrib,
      Finset.mul_sum]
    ring
  | cast i => simp [undoRows, undoSum, shiftedBlock, one_apply, pert, homogenize, add_comm]

/-- The columns of `pert` generate the entire integral kernel of `normal`. -/
theorem normal_kernel {m : ℕ} (C : IMat m) (ht : ∀ i j, j < i → C i j = 0) (T : ℤ)
    (x : Fin (m+1) → ℤ) (hx : (∑ i, x i * normal C T i) = 0) :
    ∃ z, x = (pert C T).mulVec z := by
  let V := undoRows (1 + shiftedBlock C T)
  have hd : V.det = 1 := (det_undoRows _).trans (det_one_add_shiftedBlock C ht T)
  have hc (i : Fin (m+1)) (j : Fin m) : V i j.succ = pert C T i j :=
    undoRows_shifted_succ C T i j
  -- The first row of the adjugate is exactly the normal defined by column replacement.
  have hn (k : Fin (m+1)) : V.adjugate 0 k = normal C T k := by
    have hu : V.updateCol 0 (Pi.single k 1) =
        prependCol (fun i => if i = k then 1 else 0) (pert C T) := by
      ext i j
      cases j using Fin.cases with
      | zero => simp [prependCol, Pi.single_apply, eq_comm]
      | succ j => simp [prependCol, hc]
    have h : V.cramer (Pi.single k 1) 0 = normal C T k := congrArg det hu
    simpa only [cramer_eq_adjugate_mulVec, mulVec_single_one, col_apply] using h
  let y := V.cramer x
  have hy : y 0 = 0 := by
    simpa [y, cramer_eq_adjugate_mulVec, mulVec, dotProduct, hn, mul_comm] using hx
  have hVy : V.mulVec y = x := by simp [y, hd]
  refine ⟨fun j => y j.succ, hVy.symm.trans ?_⟩
  funext i
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, hy, mul_zero, zero_add, hc]

end HeightConstruction
