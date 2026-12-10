import Submission.Gap

/-! # A common denominator bound for products of gaps -/

namespace Erdos126Aux

private def cauchyMatrix (B : Finset ℕ) : Matrix B B ℚ :=
  .of fun i j => 1 + gap i j

private theorem gap_pivot (b c h : ℕ) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) :
    (1 + gap b c) - (1 + gap b h) * (1 + gap h c) =
      gap b h * (1 + gap b c) * gap c h := by
  unfold gap
  field_simp (disch := positivity)
  ring

/-- Eliminating the new diagonal entry leaves the old matrix scaled on both sides. -/
private theorem cauchy_det_insert (B : Finset ℕ) (h : ℕ) (hnot : h ∉ B)
    (hpos : 0 < h) (hB : ∀ b ∈ B, 0 < b) :
    (cauchyMatrix (insert h B)).det = (∏ b ∈ B, gap b h) ^ 2 * (cauchyMatrix B).det := by
  classical
  let e : (B ⊕ Unit) ≃ ↥(insert h B) :=
    (Equiv.optionEquivSumPUnit B).symm.trans (Finset.subtypeInsertEquivOption hnot).symm
  let col : Matrix B Unit ℚ := .of fun i _ => 1 + gap i h
  let row : Matrix Unit B ℚ := .of fun _ j => 1 + gap h j
  have block : (cauchyMatrix (insert h B)).submatrix e e =
      Matrix.fromBlocks (cauchyMatrix B) col row 1 := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · rfl
    · rfl
    · rfl
    · change 1 + gap h h = (1 : Matrix Unit Unit ℚ) () ()
      simp [gap]
  let d : Matrix B B ℚ := Matrix.diagonal fun i => gap i h
  have schur : cauchyMatrix B - col * row = d * cauchyMatrix B * d := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique]
    simp only [d, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact gap_pivot i j h (hB i i.2) (hB j j.2) hpos
  rw [← Matrix.det_submatrix_equiv_self e (cauchyMatrix (insert h B)), block,
    Matrix.det_fromBlocks_one₂₂, schur]
  simp only [Matrix.det_mul, d, Matrix.det_diagonal, Finset.prod_coe_sort B (fun b => gap b h)]
  ring

private theorem gap_prod_insert (B : Finset ℕ) (h : ℕ) (hnot : h ∉ B) :
    (∏ z ∈ (insert h B).offDiag, gap z.1 z.2) =
      (∏ z ∈ B.offDiag, gap z.1 z.2) * (∏ b ∈ B, gap h b) * (∏ b ∈ B, gap b h) := by
  rw [Finset.offDiag_insert hnot, Finset.prod_union, Finset.prod_union]
  · simp
  · grind [Finset.disjoint_left]
  · grind [Finset.disjoint_left]

private theorem gap_prod_abs_swap (B : Finset ℕ) (h : ℕ) :
    |∏ b ∈ B, gap h b| = |∏ b ∈ B, gap b h| := by
  rw [Finset.abs_prod, Finset.abs_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [gap, abs_div, abs_sub_comm (h : ℚ) (b : ℚ), add_comm (h : ℚ) (b : ℚ)]

/-- The determinant agrees up to sign with the product over ordered distinct pairs. -/
private theorem cauchy_abs_det (B : Finset ℕ) (hpos : ∀ b ∈ B, 0 < b) :
    |(cauchyMatrix B).det| = |∏ z ∈ B.offDiag, gap z.1 z.2| := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [Matrix.det_isEmpty]
  | insert h B hnot ih =>
    have hB : ∀ b ∈ B, 0 < b := fun b hb => hpos b (Finset.mem_insert_of_mem hb)
    rw [cauchy_det_insert B h hnot (hpos h (Finset.mem_insert_self _ _)) hB,
      gap_prod_insert B h hnot]
    simp only [abs_mul, abs_pow, ih hB, gap_prod_abs_swap B h]
    ring

/-- Each term of the Leibniz expansion uses one entry per index, so the entire
sum has denominator dividing the same power of the common denominator. -/
private theorem det_den_dvd {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ)
    (Q : ℕ) (hA : ∀ i j, (A i j).den ∣ Q) : A.det.den ∣ Q ^ Fintype.card ι := by
  classical
  rw [Matrix.det_apply']
  apply (Finset.Rat.den_sum_dvd_lcm_den _ _).trans
  apply Finset.lcm_dvd
  intro σ _
  apply (Rat.mul_den_dvd _ _).trans
  simp only [Rat.den_intCast, one_mul]
  apply (Finset.Rat.den_prod_dvd_prod_den _ _).trans
  simpa using Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun i => (A (σ i) i).den)
    (fun _ => Q) (fun i _ => hA (σ i) i)

-- Positivity of Q is included in the interface; the Leibniz argument also works for Q = 0.
set_option linter.unusedVariables false in
/-- A common denominator for the gaps only needs to be raised to the number of
indices, not the number of off-diagonal pairs. -/
theorem gap_product_den_dvd (B : Finset ℕ) (hpos : ∀ b ∈ B, 0 < b) (Q : ℕ) (hQpos : 0 < Q)
    (hQ : ∀ b ∈ B, ∀ c ∈ B, (gap b c).den ∣ Q) :
    (∏ z ∈ B.offDiag, gap z.1 z.2).den ∣ Q ^ B.card := by
  have hd := congrArg Rat.den (cauchy_abs_det B hpos)
  simp only [Rat.den_abs_eq_den] at hd
  rw [← hd, ← Fintype.card_coe B]
  apply det_den_dvd
  intro i j
  simpa [cauchyMatrix] using hQ i i.2 j j.2

end Erdos126Aux
