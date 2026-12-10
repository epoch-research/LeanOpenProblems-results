import Submission.OddIter
import Submission.RadixTransfer

/-! Delete the tag column: the column-sum identity computes all cofactors. -/
namespace OddAmp
open Matrix Finset ErdosRadixTransfer

private lemma cofactor_eq {d : ℕ} (C : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (b : Fin (d+1))
    (W : ℚ) (hC : Cols C b W) (i : Fin (d+1)) : W * C.adjugate b i = C.det := by
  calc
    W * C.adjugate b i = ∑ j, (∑ k, C k j) * C.adjugate j i := by
      simp_rw [hC _]
      simp [ite_mul]
    _ = ∑ k, (C * C.adjugate) k i := by simp only [sum_mul, Matrix.mul_apply]; rw [sum_comm]
    _ = C.det := by simp [mul_adjugate, one_apply, mul_ite]

theorem small_templates : ∀ H > (0:ℝ), ∃ (d:ℕ) (A:Matrix (Fin (d+1)) (Fin d) ℚ) (η:ℝ),
      A.rank = d ∧ Admissible A ∧ MinorBound A η ∧ η < H := by
  classical
  intro H hH
  obtain ⟨d,C,b,W,hF,hC,hW,hn,he⟩ := small_square H hH
  let A := C.submatrix id b.succAbove
  refine ⟨d,A,|(C.det:ℝ)|/(W:ℝ), ?_, ?_, ?_, he⟩
  · have hl : LinearIndependent ℚ A.col := (linearIndependent_cols_of_det_ne_zero hn).comp _ Fin.succAbove_right_injective
    rw [Matrix.rank_eq_finrank_span_cols]
    simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hl).symm
  · intro w hw
    by_contra! hsmall
    let z : Fin (d+1) → ℤ := b.insertNth (0:ℤ) w
    have hz := hF z (by simp [z]) (fun i => by
      simp only [mulVec, dotProduct, Fin.sum_univ_succAbove _ b, z, Fin.insertNth_apply_same,
        Int.cast_zero, mul_zero, zero_add, Fin.insertNth_apply_succAbove]
      exact hsmall i)
    apply hw
    funext j
    simpa [z] using congrFun hz (b.succAbove j)
  · intro i
    have h := congrArg abs (cofactor_eq C b W hC i)
    rw [abs_mul, abs_of_pos hW, adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow] at h
    norm_num at h
    change |((C.submatrix i.succAbove b.succAbove).det : ℝ)| ≤ _
    apply (le_div_iff₀ (by exact_mod_cast hW)).mpr
    have h' := le_of_eq h
    rw [mul_comm] at h'
    exact_mod_cast h'

end OddAmp
