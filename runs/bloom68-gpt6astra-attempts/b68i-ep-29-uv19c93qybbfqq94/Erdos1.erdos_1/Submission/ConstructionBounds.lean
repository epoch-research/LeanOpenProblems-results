import Submission.ConstructionDefs

/-!
Uniform parameter, cardinality, decay, and generator bounds for the simplified
all-level construction. The height proof uses an integer-scaled error invariant.
-/

namespace Erdos1Construction

/-- Uniform positive parameter bounds for the simplified construction. -/
theorem parameter_bounds (k : ℕ) :
    0 < auxT k ∧ 2 * auxT k ≤ auxN k ∧
      0 < auxP k ∧ auxP k ≤ auxT k ∧ 2 * auxP k ≤ auxN k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rcases ih with ⟨hT, hTN, hP, hPT, hPN⟩
      have hN : 0 < auxN k := by linarith
      have hA : 0 < auxN k - auxT k := by linarith
      have hB : 0 < 2 * auxN k - auxT k := by linarith
      have hAP := mul_le_mul_of_nonneg_left hPT hA.le
      have hAB := mul_le_mul_of_nonneg_right
        (show auxN k - auxT k ≤ 2 * auxN k - auxT k by linarith) hT.le
      have hPN' := mul_le_mul_of_nonneg_left hPN hA.le
      have hAN := mul_le_mul_of_nonneg_right
        (show auxN k - auxT k ≤ auxN k by linarith) hN.le
      rw [auxT_succ, auxN_succ, auxP_succ]
      refine ⟨mul_pos hT hB, ?_, mul_pos hA hP, ?_, ?_⟩
      · nlinarith [sq_nonneg (auxN k - auxT k)]
      · nlinarith
      · nlinarith [sq_nonneg (auxN k)]

theorem auxN_pos (k : ℕ) : 0 < auxN k := by
  have h := parameter_bounds k
  linarith [h.1, h.2.1]

theorem auxT_pos (k : ℕ) : 0 < auxT k := (parameter_bounds k).1

theorem auxP_pos (k : ℕ) : 0 < auxP k := (parameter_bounds k).2.2.1

@[simp] theorem index_card_zero : Fintype.card (Index 0) = 1 := by
  change Fintype.card Unit = 1
  exact Fintype.card_unit

/-- The root and the two child trees give the cardinality recurrence. -/
theorem index_card_succ (k : ℕ) :
    Fintype.card (Index (k + 1)) =
      1 + (Fintype.card (Index k) + Fintype.card (Index k)) := by
  change Fintype.card (Unit ⊕ (Index k ⊕ Index k)) = _
  simp only [Fintype.card_sum, Fintype.card_unit]

/-- The auxiliary modulus is exactly the cardinality of the Boolean cube. -/
theorem auxN_card (k : ℕ) : auxN k = (2 : ℤ) ^ Fintype.card (Index k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [auxN_succ, ih, index_card_succ]
      simp only [pow_add, pow_one, pow_two]

/-- The ratio of the height parameter to the auxiliary modulus decays. -/
theorem decay_bound (k : ℕ) : ((k : ℤ) + 4) * auxT k ≤ 2 * auxN k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have h := parameter_bounds k
      have hB : 0 ≤ 2 * auxN k - auxT k := by linarith [h.1, h.2.1]
      have hmul := mul_nonneg
        (show 0 ≤ 2 * auxN k - ((k : ℤ) + 4) * auxT k by linarith) hB
      simp only [Nat.cast_add, Nat.cast_one, auxT_succ, auxN_succ]
      nlinarith only [hmul, sq_nonneg (auxT k)]

/-- All auxiliary weights lie in the positive half of their modulus. -/
theorem coeff_bounds (k : ℕ) (i : Index k) :
    0 < coeff k i ∧ 2 * coeff k i ≤ auxN k := by
  induction k with
  | zero => norm_num [coeff]
  | succ k ih =>
      have h := parameter_bounds k
      have hN := auxN_pos k
      have hA : 0 < auxN k - auxT k := by linarith [h.1, h.2.1]
      rcases i with u | (i | i)
      · change 0 < auxT (k + 1) ∧ 2 * auxT (k + 1) ≤ auxN (k + 1)
        exact ⟨auxT_pos (k + 1), (parameter_bounds (k + 1)).2.1⟩
      · simp only [coeff, auxN_succ]
        rcases ih i with ⟨hc, hcN⟩
        refine ⟨mul_pos (mul_pos (by norm_num) hN) hc, ?_⟩
        have hb := mul_le_mul_of_nonneg_left hcN hN.le
        nlinarith only [hb]
      · simp only [coeff, auxN_succ]
        rcases ih i with ⟨hc, hcN⟩
        refine ⟨mul_pos (mul_pos (by norm_num) hA) hc, ?_⟩
        have hb := mul_le_mul_of_nonneg_left hcN hA.le
        have ha := mul_le_mul_of_nonneg_right
          (show auxN k - auxT k ≤ auxN k by linarith [h.1]) hN.le
        nlinarith only [hb, ha]

/-- Integer-scaled height invariant; no division or choice of lifts is used. -/
theorem tag_error_bounds (k : ℕ) (i : Index k) :
    -(auxN k * auxT k) ≤ auxN k * tag k i - 2 * auxP k * coeff k i ∧
      auxN k * tag k i - 2 * auxP k * coeff k i ≤ auxN k * auxT k := by
  induction k with
  | zero => norm_num [coeff, tag]
  | succ k ih =>
      have h := parameter_bounds k
      have hN := auxN_pos k
      have hB : 0 ≤ 2 * auxN k - auxT k := by linarith [h.1, h.2.1]
      rcases i with u | (i | i)
      · simp only [coeff, tag, mul_zero, zero_sub]
        have hn := parameter_bounds (k + 1)
        have hmul := mul_le_mul_of_nonneg_right hn.2.2.2.2 hn.1.le
        have hPT := mul_nonneg hn.2.2.1.le hn.1.le
        have hNT := mul_nonneg (auxN_pos (k + 1)).le hn.1.le
        constructor <;> nlinarith only [hmul, hPT, hNT]
      · simp only [coeff, tag, auxN_succ, auxT_succ, auxP_succ, leftCongruence]
        have hscale : 0 ≤ 2 * auxN k * (2 * auxN k - auxT k) :=
          mul_nonneg (mul_nonneg (by norm_num) hN.le) hB
        constructor
        · have hlo := mul_le_mul_of_nonneg_left (ih i).1 hscale
          nlinarith only [hlo]
        · have hhi := mul_le_mul_of_nonneg_left (ih i).2 hscale
          nlinarith only [hhi]
      · simp only [coeff, tag, auxN_succ, auxT_succ, auxP_succ, rightCongruence]
        have hc := coeff_bounds k i
        have hprod := mul_le_mul h.2.2.2.2 hc.2
          (mul_nonneg (by norm_num : (0 : ℤ) ≤ 2) hc.1.le) hN.le
        have hbound : 4 * auxP k * coeff k i ≤ 2 * (auxN k) ^ 2 := by
          nlinarith only [hprod, sq_nonneg (auxN k)]
        have hT' : 0 ≤ auxT k * (2 * auxN k - auxT k) := mul_nonneg h.1.le hB
        have hhi := mul_le_mul_of_nonneg_right hbound hT'
        have hlo := mul_nonneg
          (mul_nonneg (by norm_num : (0 : ℤ) ≤ 2) (sq_nonneg (auxN k))) hT'
        have he := mul_nonneg
          (mul_nonneg (by norm_num : (0 : ℤ) ≤ 4) (mul_nonneg h.2.2.1.le hc.1.le)) hT'
        constructor <;> nlinarith only [hhi, hlo, he]

/-- Convert the integer-scaled invariant to strict positivity and height. -/
private theorem height_of_scaled_error (N T P c t : ℤ)
    (hN : 0 < N) (hP : 0 < P) (hPT : P ≤ T)
    (hc : 0 < c) (hc2 : 2 * c ≤ N)
    (hlo : -(N * T) ≤ N * t - 2 * P * c)
    (hhi : N * t - 2 * P * c ≤ N * T) :
    0 < T + t ∧ T + t ≤ 3 * T := by
  have hPc := mul_pos hP hc
  have hPcN := mul_le_mul_of_nonneg_left hc2 hP.le
  have hPNT := mul_le_mul_of_nonneg_right hPT hN.le
  constructor
  · by_contra h
    have hz := mul_nonpos_of_nonneg_of_nonpos hN.le (show T + t ≤ 0 by omega)
    nlinarith
  · by_contra h
    have hz := mul_pos hN (show 0 < T + t - 3 * T by omega)
    nlinarith

/-- Every generator in every level is positive and at most three times `auxT`. -/
theorem generator_bounds (k : ℕ) (i : Index k) :
    0 < gen k i ∧ gen k i ≤ 3 * auxT k := by
  have hp := parameter_bounds k
  have hc := coeff_bounds k i
  have he := tag_error_bounds k i
  exact height_of_scaled_error (auxN k) (auxT k) (auxP k) (coeff k i) (tag k i)
    (auxN_pos k) hp.2.2.1 hp.2.2.2.1 hc.1 hc.2 he.1 he.2

end Erdos1Construction
