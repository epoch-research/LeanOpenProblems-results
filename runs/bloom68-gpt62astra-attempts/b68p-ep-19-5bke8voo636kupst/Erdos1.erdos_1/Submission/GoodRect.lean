import Submission.RectDefs

/-! # Restricting a good matrix to the zero-sum lattice -/

namespace E1

open Matrix
open scoped BigOperators Matrix

/-- The columns `e_{j+1} - e_0`: the first row is all `-1`, and the tail is the identity. -/
private def diffCols (d : ℕ) : Matrix (Fin (d+1)) (Fin d) ℚ :=
  Matrix.of fun i j => Fin.cons (α := fun _ => ℚ) (-1) (fun k => (1 : Matrix (Fin d) (Fin d) ℚ) k j) i

private theorem det_aug_diffCols {d : ℕ} (v : Fin (d+1) → ℚ) :
    (aug v (diffCols d)).det = ∑ i, v i := by
  have hzero : ∀ j ≠ 0, (∑ i, aug v (diffCols d) i j) = 0 := by
    intro j
    refine Fin.cases (by simp) (fun k _ => ?_) j
    simp [Fin.sum_univ_succ, aug, diffCols, Matrix.one_apply]
  have hminor : (aug v (diffCols d)).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [aug, diffCols]
  rw [Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det _ 0 0 hzero]
  simp only [Fin.succAbove_zero, hminor, Matrix.det_one, Fin.val_zero, zero_add, pow_zero,
    one_mul, mul_one]
  simp [aug]

private theorem mul_aug {d : ℕ} (Q : Matrix (Fin (d+1)) (Fin (d+1)) ℚ)
    (v : Fin (d+1) → ℚ) (T : Matrix (Fin (d+1)) (Fin d) ℚ) :
    Q * aug v T = aug (Q *ᵥ v) (Q * T) := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [aug, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]

private theorem normal_mul_diffCols {d : ℕ} {Q : Matrix (Fin (d+1)) (Fin (d+1)) ℚ}
    {s : ℚ} (h : Good Q s) (i : Fin (d+1)) : normal (Q * diffCols d) i = Q.det / s := by
  let b := Q⁻¹ *ᵥ Pi.single i 1
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr h.dpos.ne'
  have hb : Q *ᵥ b = Pi.single i 1 := by
    simp only [b, Matrix.mulVec_mulVec, Q.mul_nonsing_inv hu, Matrix.one_mulVec]
  have hsum : (∑ k, (Q *ᵥ b) k) = s * ∑ k, b k := by
    simp only [Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [← Finset.sum_mul, h.colsum]
  rw [normal, ← hb, ← mul_aug, Matrix.det_mul, det_aug_diffCols]
  apply (eq_div_iff h.spos.ne').2
  rw [mul_assoc, mul_comm _ s, ← hsum, hb]
  simp [Pi.single_apply]

/-- Restrict a good square matrix to the integer zero-sum lattice, in its difference basis. -/
theorem good_rect {d : ℕ} {Q : Matrix (Fin (d+1)) (Fin (d+1)) ℚ} {s : ℚ} (h : Good Q s) :
    ∃ T : Matrix (Fin (d+1)) (Fin d) ℚ, (∀ i, normal T i = Q.det / s) ∧
      (∀ z : Fin d → ℤ, (∀ i, |(T *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0) ∧
      ∃ L : Matrix (Fin d) (Fin (d+1)) ℚ, L * T = 1 := by
  refine ⟨Q * diffCols d, normal_mul_diffCols h, ?_, ?_⟩
  · intro z hsmall
    let w : Fin (d+1) → ℤ := Fin.cons (-∑ j, z j) z
    have hw : diffCols d *ᵥ (fun j => (z j : ℚ)) = fun i => (w i : ℚ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [w, diffCols, Matrix.mulVec_apply_eq_sum, Finset.sum_neg_distrib]
      · simp [w, diffCols, Matrix.mulVec_apply_eq_sum, Matrix.one_apply, ite_mul]
    have hsum : (∑ i, w i) = 0 := by simp [w, Fin.sum_univ_succ]
    have hz := h.sep w hsum (by simpa only [← Matrix.mulVec_mulVec, hw] using hsmall)
    funext j
    simpa [w] using congrFun hz j.succ
  · -- Discard the first row of the inverse: the tail of `diffCols d` is the identity.
    refine ⟨(Q⁻¹).submatrix Fin.succ id, ?_⟩
    change (Q⁻¹ * (Q * diffCols d)).submatrix Fin.succ id = 1
    rw [Q.nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr h.dpos.ne')]
    ext i j
    simp [diffCols]

end E1
