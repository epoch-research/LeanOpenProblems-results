import Submission.FlowDefs

namespace DSSCounter.Flow

open Matrix

private theorem haar_header (n : ℕ) (w : Leaf n → ℤ) : haar n w (root n) = w := by
  cases n with
  | zero => rfl
  | succ n => exact updateRow_self (M := _) (i := Sum.inl (root n)) (b := w)

private theorem haar_update_header (n : ℕ) (w : Leaf n → ℤ) :
    (haar n 1).updateRow (root n) w = haar n w := by
  cases n with
  | zero =>
    ext (i : Unit) j
    cases i
    exact congrFun (updateRow_self (M := haar 0 1) (i := root 0) (b := w)) j
  | succ n => exact updateRow_idem _ (Sum.inl (root n)) _ _

/-- Updating row `i` with a combination of rows `i` and `j` contributes only the
coefficient of row `i` to the determinant. -/
private theorem det_two_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    {i j : ι} (h : i ≠ j) (a b : ℤ) :
    (A.updateRow i (a • A i + b • A j)).det = a * A.det := by
  simp only [det_updateRow_add, det_updateRow_smul, updateRow_eq_self,
    det_updateRow_eq_zero h.symm, mul_zero, add_zero]

/-- In the two child header slots the recursion sends `(L,R)` to `(L+R,L-R)`,
and hence multiplies the block-diagonal determinant by `-2`. -/
private theorem haar_det_one_succ (n : ℕ) :
    (haar (n+1) 1).det = -2 * (haar n 1).det ^ 2 := by
  let W := haar n 1
  let B := Matrix.fromBlocks W 0 0 W
  let L : Leaf n ⊕ Leaf n := Sum.inl (root n)
  let R : Leaf n ⊕ Leaf n := Sum.inr (root n)
  have hlr : L ≠ R := Sum.inl_ne_inr
  let M := B.updateRow R (splitRow n)
  have hs : splitRow n = (-1 : ℤ) • B R + (1 : ℤ) • B L := by
    funext j
    cases j <;> simp [B, R, L, W, splitRow, haar_header]
  have hm : M.det = (-1) * B.det := by
    change (B.updateRow R (splitRow n)).det = _
    rw [hs, det_two_rows B hlr.symm]
  have ht : (1 : Leaf n ⊕ Leaf n → ℤ) = (2 : ℤ) • M L + (-1 : ℤ) • M R := by
    funext j
    cases j <;> simp [M, B, R, L, W, splitRow, haar_header]
  change (M.updateRow L 1).det = -2 * W.det ^ 2
  rw [ht, det_two_rows M hlr, hm]
  dsimp only [B]
  rw [det_fromBlocks_zero₂₁]
  ring

private theorem haar_det_one (n : ℕ) : |(haar n 1).det| = (2 : ℤ) ^ (2^n - 1) := by
  induction n with
  | zero =>
    change |Matrix.det (Matrix.of (fun (_ _ : Unit) => (1 : ℤ)))| = _
    rw [Matrix.det_unique (n := Unit)]
    rfl
  | succ n ih =>
    rw [haar_det_one_succ, abs_mul, abs_pow, ih]
    have hp : 0 < 2^n := Nat.two_pow_pos n
    have he : 2^(n+1) - 1 = (2^n - 1) * 2 + 1 := by rw [pow_succ]; omega
    rw [he, pow_succ _ ((2^n - 1) * 2), pow_mul, abs_neg, abs_two, mul_comm]

/-- All non-header rows have sum zero; the unweighted header has sum `2^n`. -/
private theorem haar_row_sum (n : ℕ) (i : Leaf n) :
    (∑ j, haar n 1 i j) = if i = root n then (2 : ℤ)^n else 0 := by
  induction n with
  | zero =>
    cases i
    decide
  | succ n ih =>
    let A := haar n 1
    let B := fromBlocks A 0 0 A
    let s : Leaf n ⊕ Leaf n → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
    revert i
    change ∀ i : Leaf n ⊕ Leaf n, (∑ j : Leaf n ⊕ Leaf n, ((B.updateRow (Sum.inr (root n)) s).updateRow
        (Sum.inl (root n)) (fun _ => 1)) i j) =
      if i = Sum.inl (root n) then (2 : ℤ)^(n+1) else 0
    intro i
    cases i with
    | inl k =>
      by_cases h : k = root n
      · subst k
        simp [card_leaf, pow_succ, mul_two]
      · simp [B, A, updateRow_apply, h, Fintype.sum_sum_type, ih]
    | inr k =>
      by_cases h : k = root n
      · subst k
        simp [s, updateRow_apply, Fintype.sum_sum_type]
      · simp [B, A, updateRow_apply, h, Fintype.sum_sum_type, ih]

private theorem haar_mulVec_one (n : ℕ) :
    haar n 1 *ᵥ 1 = Pi.single (root n) ((2 : ℤ)^n) := by
  funext i
  simp [mulVec, dotProduct, haar_row_sum, Pi.single_apply]

/-- Pair Cramer's rule for the transpose with the all-ones vector. The row-sum
identity leaves just the determinant with the header replaced by `w`. -/
private theorem haar_det_signed (n : ℕ) (w : Leaf n → ℤ) :
    (2 : ℤ)^n * (haar n w).det = (haar n 1).det * ∑ i, w i := by
  let W := haar n 1
  let c := W.transpose.cramer w
  calc
    (2 : ℤ)^n * (haar n w).det = Pi.single (root n) ((2 : ℤ)^n) ⬝ᵥ c := by
      simp only [single_dotProduct, c, cramer_transpose_apply, W, haar_update_header]
    _ = (W *ᵥ 1) ⬝ᵥ c := by rw [← haar_mulVec_one]
    _ = 1 ⬝ᵥ (W.transpose *ᵥ c) := by rw [dotProduct_mulVec, vecMul_transpose]
    _ = W.det * ∑ i, w i := by
      simp [c, one_dotProduct, Finset.mul_sum]

/-- The determinant of the weighted-header Haar matrix depends only on the total weight. -/
theorem haar_det (n : ℕ) (w : Leaf n → ℤ) :
    (2 : ℤ)^n * |(haar n w).det| = 2^(2^n-1) * |∑ i, w i| := by
  simpa only [abs_mul, abs_pow, abs_two, haar_det_one] using congrArg abs (haar_det_signed n w)

end DSSCounter.Flow
