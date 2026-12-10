import Submission.ApproximationAnalysis

/-! The complete flat-certificate to integer-set bridge. -/

noncomputable section
open scoped BigOperators
open Matrix

namespace Erdos1IntegerBridge

/-- Primitive affine approximation and binary amplification require no
external approximation axiom. -/
theorem flatIntegerApproximation : FlatIntegerApproximation := by
  intro n C ε hε
  obtain ⟨d, a, hd, ha⟩ := clear_denominators
    (fun p : Fin n × Fin n => C.basis p.1 p.2.succ)
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => a (i, j)
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hAij : ∀ i j, (A i j : ℚ) = (d : ℚ) * C.basis i j.succ := fun i j => ha (i, j)
  have hAmap : A.map (fun x => (x : ℚ)) =
      (d : ℚ) • C.basis.submatrix id Fin.succ := by
    ext i j
    exact hAij i j
  have hAdet : (A.det : ℚ) = (d : ℚ) ^ n * (C.basis.submatrix id Fin.succ).det := by
    rw [Int.cast_det, hAmap, Matrix.det_smul]
    simp
  have hAne : A.det ≠ 0 := by
    intro hz
    have hh := mul_ne_zero (pow_ne_zero n hdQ.ne') C.projected_det_ne_zero
    apply hh
    rw [← hAdet, hz, Int.cast_zero]
  have hFA : ∀ i j, (flatRows A i j : ℚ) = (d : ℚ) * C.basis i j := by
    intro i j
    refine Fin.cases ?_ (fun j => hAij i j) j
    have hsum := C.row_sum i
    rw [Fin.sum_univ_succ] at hsum
    simp only [flatRows_zero, Int.cast_neg, Int.cast_sum, hAij, ← Finset.mul_sum]
    nlinarith
  obtain ⟨U, R, P, E, hU, hR, hE⟩ := exists_primitive_perturbation A hAne
  have hRij : ∀ i j, (R i j : ℚ) =
      (d : ℚ) * ∑ l, (U i l : ℚ) * C.basis l j := by
    intro i j
    rw [hR]
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hFA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hRflat : ∀ i, ∑ j, R i j = 0 := by
    intro i
    rw [hR]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, flatRows_row_sum, mul_zero, Finset.sum_const_zero]
  have hRproj : R.submatrix id Fin.succ = U * A := by
    rw [hR]
    ext i j
    rfl
  have hRne : (R.submatrix id Fin.succ).det ≠ 0 := by
    rw [hRproj, Matrix.det_mul]
    exact mul_ne_zero hU.ne_zero hAne
  have hUabs : |(U.det : ℚ)| = 1 := by
    rcases Int.isUnit_iff.mp hU with hh | hh <;> simp [hh]
  have hnormQ : |((R.submatrix id Fin.succ).det : ℚ)| =
      (d : ℚ) ^ n * C.projectedDet := by
    rw [hRproj, Matrix.det_mul, Int.cast_mul, abs_mul, hUabs, one_mul,
      hAdet, abs_mul, abs_of_pos (pow_pos hdQ n)]
    rfl
  have hnormR : |((R.submatrix id Fin.succ).det : ℝ)| =
      (d : ℝ) ^ n * (C.projectedDet : ℝ) := by
    have hh := congrArg (fun x : ℚ => (x : ℝ)) hnormQ
    simpa using hh
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmin : ∀ z : Fin n → ℤ, z ≠ 0 →
      (d : ℝ) ≤ ‖Matrix.vecMul (fun i => (z i : ℝ)) (R.map (fun x => (x : ℝ)))‖ := by
    intro z hz
    by_contra hn
    have hn' : ‖Matrix.vecMul (fun i => (z i : ℝ)) (R.map (fun x => (x : ℝ)))‖ < d :=
      lt_of_not_ge hn
    let y := Matrix.vecMul z U
    have he : ∀ j, (∑ i, (z i : ℚ) * (R i j : ℚ)) =
        (d : ℚ) * ∑ l, (y l : ℚ) * C.basis l j := by
      intro j
      calc
        _ = ∑ i, ∑ l, (d : ℚ) * (z i : ℚ) * (U i l : ℚ) * C.basis l j := by
          simp only [hRij, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro l _
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          simp only [y, Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul,
            Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro i _
          ring
    have hy : ∀ l, y l = 0 := C.admissible y (by
      intro j
      have hj := (norm_le_pi_norm
        (Matrix.vecMul (fun i => (z i : ℝ)) (R.map (fun x => (x : ℝ)))) j).trans_lt hn'
      change ‖∑ i, (z i : ℝ) * (R i j : ℝ)‖ < (d : ℝ) at hj
      rw [Real.norm_eq_abs] at hj
      have hjQ : |∑ i, (z i : ℚ) * (R i j : ℚ)| < (d : ℚ) := by exact_mod_cast hj
      rw [he j, abs_mul, abs_of_pos hdQ] at hjQ
      nlinarith)
    apply hz
    apply Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det U).mpr hU)
    change Matrix.vecMul z U = Matrix.vecMul (0 : Fin n → ℤ) U
    rw [Matrix.zero_vecMul]
    ext l
    exact hy l
  apply integer_approximation_of_primitive_perturbation R P E hE hRflat hRne
    (d : ℝ) hdR hmin ε
  rw [hnormR]
  simpa only [mul_div_cancel_left₀ _ (pow_ne_zero n hdR.ne')] using hε

/-- Unconditional integer counterexamples at every positive real scale. -/
theorem arbitrarily_small_integer_sets (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
      (fun (S : A.powerset) => S.val.sum id).Injective ∧
      N ≠ 0 ∧ (N : ℝ) < ε * (2 : ℝ) ^ A.card :=
  counterexamples_of_flatIntegerApproximation flatIntegerApproximation ε hε

end Erdos1IntegerBridge
