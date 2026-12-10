import Submission.OddInterface

/-! Composition of an outer free matrix and identical inner decoder blocks. -/

namespace OddAmp
open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Act by `C` on the `e`-slice of the product and by the identity on all other slices. -/
private def tagLift (C : Matrix ι ι ℚ) (e : κ) : Matrix (ι × κ) (ι × κ) ℚ :=
  blockDiagonal fun k : κ => if k = e then C else 1

/-- Act by one copy of `D` in each block indexed by the first coordinate. -/
private def copies (D : Matrix κ κ ℚ) : Matrix (ι × κ) (ι × κ) ℚ :=
  reindex (Equiv.prodComm κ ι) (Equiv.prodComm κ ι) (blockDiagonal fun _ : ι => D)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private lemma copies_apply (D : Matrix κ κ ℚ) (i j : ι) (k l : κ) :
    copies D (i,k) (j,l) = if i = j then D k l else 0 := rfl

omit [DecidableEq ι] in
private lemma slice_action (A : κ → Matrix ι ι ℚ) (v : ι × κ → ℚ) (i : ι) (k : κ) :
    (blockDiagonal A *ᵥ v) (i,k) = (A k *ᵥ fun j => v (j,k)) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

private lemma tagLift_action (C : Matrix ι ι ℚ) (e : κ) (v : ι × κ → ℚ) (i : ι) (k : κ) :
    (tagLift C e *ᵥ v) (i,k) = if k = e then (C *ᵥ fun j => v (j,e)) i else v (i,k) := by
  rw [tagLift, slice_action]
  by_cases hk : k = e <;> simp [hk]

omit [DecidableEq κ] in
private lemma copies_action (D : Matrix κ κ ℚ) (v : ι × κ → ℚ) (i : ι) (k : κ) :
    (copies D *ᵥ v) (i,k) = (D *ᵥ fun l => v (i,l)) k := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type_right, copies_apply, ite_mul]

omit [DecidableEq κ] in
private lemma copies_col (D : Matrix κ κ ℚ) (p : ι × κ) :
    ∑ u, copies D u p = ∑ k, D k p.2 := by
  rcases p with ⟨j,l⟩
  simp [Fintype.sum_prod_type_right, copies_apply]

private lemma composed_cols (C : Matrix ι ι ℚ) (b : ι) (W : ℚ) (hcol : Cols C b W)
    (D : Matrix κ κ ℚ) (e : κ) (Q : ℚ) (hcols : Cols D e Q) :
    Cols (copies D * tagLift C e) (b,e) (W*Q) := by
  rintro ⟨j,l⟩
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp_rw [← sum_mul, copies_col, hcols _]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  by_cases hl : l = e
  · subst l
    simp [tagLift, ← mul_sum, hcol j, mul_ite, mul_comm]
  · simp [tagLift, blockDiagonal_apply, hl, Ne.symm hl]

private lemma det_tagLift (C : Matrix ι ι ℚ) (e : κ) : (tagLift C e).det = C.det := by
  rw [tagLift, det_blockDiagonal]
  have h (k : κ) : (if k = e then C else 1).det = if k = e then C.det else 1 := by
    by_cases hk : k = e <;> simp [hk]
  simp_rw [h]
  simp

private lemma det_copies (D : Matrix κ κ ℚ) :
    (copies (ι := ι) D).det = D.det ^ Fintype.card ι := by
  rw [copies, det_reindex_self, det_blockDiagonal]
  simp

/-- Substitute a decoder block for each output of a free matrix, using its tag as the
corresponding input of the outer matrix. The new distinguished input is `(b,e)`. -/
theorem compose (C : Matrix ι ι ℚ) (b : ι) (W : ℚ) (hfree : Free C b) (hcol : Cols C b W)
    (D : Matrix κ κ ℚ) (e : κ) (Q : ℚ) (hdec : Decoder D e) (hcols : Cols D e Q) :
    ∃ M : Matrix (ι × κ) (ι × κ) ℚ,
      Free M (b,e) ∧ Cols M (b,e) (W*Q) ∧ |M.det| = |C.det| * |D.det|^(Fintype.card ι) := by
  refine ⟨copies D * tagLift C e, ?_, composed_cols C b W hcol D e Q hcols, ?_⟩
  · intro z hb hsmall
    let y : ι → ℤ := fun i => z (i,e)
    let t : ι → ℚ := C *ᵥ fun i => (y i : ℚ)
    have hdecoded (i : ι) : |t i| < 1 ∧ (t i = 0 → ∀ k, k ≠ e → z (i,k) = 0) := by
      apply hdec (fun k => z (i,k)) (t i)
      intro k
      have hs := hsmall (i,k)
      rw [← mulVec_mulVec, copies_action] at hs
      simpa only [tagLift_action] using hs
    have hy : y = 0 := hfree y hb (fun i => (hdecoded i).1)
    have ht (i : ι) : t i = 0 := by simp [t, hy, mulVec, dotProduct]
    funext ⟨i,k⟩
    by_cases hk : k = e
    · subst k
      exact congrFun hy i
    · exact (hdecoded i).2 (ht i) k hk
  · rw [det_mul, det_copies, det_tagLift, abs_mul, abs_pow, mul_comm]

end OddAmp
