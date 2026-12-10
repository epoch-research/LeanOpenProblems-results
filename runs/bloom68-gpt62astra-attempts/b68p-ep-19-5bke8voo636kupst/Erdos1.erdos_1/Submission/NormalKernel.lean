import Submission.RectDefs

/-! # Kernel of the normal to a rectangular integer matrix -/

namespace E1

open Matrix
open scoped BigOperators Matrix

/-- Expanding along column zero expresses the augmented determinant in terms of the normal. -/
private theorem det_aug_eq_sum_normal {d : ℕ} (z : Fin (d+1) → ℤ)
    (B : Matrix (Fin (d+1)) (Fin d) ℤ) :
    (aug z B).det = ∑ i, normal B i * z i := by
  have expand (v : Fin (d+1) → ℤ) :
      (aug v B).det =
        ∑ i : Fin (d+1), (-1 : ℤ) ^ (i : ℕ) * v i * (B.submatrix i.succAbove id).det :=
    Matrix.det_succ_column_zero _
  simp [normal, expand, Pi.single_apply, mul_ite, ite_mul, mul_right_comm]

/-- If the columns of `B` admit a left inverse, they span the kernel of its normal over `ℤ`. -/
theorem normal_kernel {d : ℕ} {B : Matrix (Fin (d+1)) (Fin d) ℤ}
    {L : Matrix (Fin d) (Fin (d+1)) ℤ} (hL : L * B = 1) (z : Fin (d+1) → ℤ)
    (hz : (∑ i, normal B i * z i) = 0) : B *ᵥ (L *ᵥ z) = z := by
  obtain ⟨v, hv, hker⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr ((det_aug_eq_sum_normal z B).trans hz)
  have hrel : v 0 • z = -(B *ᵥ Fin.tail v) := by
    apply eq_neg_of_add_eq_zero_left
    funext i
    simpa [aug, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, Fin.tail, mul_comm]
      using congrFun hker i
  have htail : v 0 • (L *ᵥ z) = -Fin.tail v := by
    simpa only [Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
      using congrArg (L *ᵥ ·) hrel
  have hc : v 0 ≠ 0 := by
    intro hc
    have ht : Fin.tail v = 0 := by simpa [hc] using htail.symm
    exact hv (funext fun i => Fin.cases hc (fun j => congrFun ht j) i)
  apply (smul_right_inj hc).mp
  rw [← Matrix.mulVec_smul, htail, Matrix.mulVec_neg, ← hrel]

end E1
