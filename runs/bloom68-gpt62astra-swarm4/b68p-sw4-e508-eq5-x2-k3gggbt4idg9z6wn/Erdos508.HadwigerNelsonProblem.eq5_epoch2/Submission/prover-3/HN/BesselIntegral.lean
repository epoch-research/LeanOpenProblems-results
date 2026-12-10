import Mathlib

/-!
# A stationary phase estimate for the cosine integral

This estimate is independent of the plane and of the definition of circle averages.
On a quadrant away from the stationary point we integrate by parts with weight `1 / sin x`.
Its derivative has one sign, so its total variation costs only an endpoint term.
-/

namespace HN.Bessel

open Real Set MeasureTheory

/-- The unit-modulus integrand in the angular representation of the circle symbol. -/
noncomputable def phase (s x : ℝ) : ℂ := Complex.exp (((s * cos x : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_phase (s x : ℝ) : ‖phase s x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem continuous_phase (s : ℝ) : Continuous (phase s) := by
  unfold phase
  fun_prop

private theorem integrable_phase (s a b : ℝ) : IntervalIntegrable (phase s) volume a b :=
  (continuous_phase s).intervalIntegrable _ _

/-- The length bound, used on arcs containing a stationary point. -/
theorem norm_integral_phase_le_length (s : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ x in a..b, phase s x‖ ≤ b - a := by
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
      (f := phase s) (fun x _ ↦ (norm_phase s x).le))

private theorem hasDerivAt_phase (s x : ℝ) :
    HasDerivAt (phase s) (sin x • (-(s : ℂ) * Complex.I * phase s x)) x := by
  have h := ((((hasDerivAt_cos x).const_mul s).ofReal_comp).mul_const Complex.I).cexp
  apply h.congr_deriv
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, phase]
  ring

/-- The nonstationary part of a quadrant. Multiplying by `|s|` avoids dividing by
frequency, since the sine factor in the derivative already cancels the weight. -/
private theorem nonstationary (s : ℝ) {a : ℝ} (ha : 0 < a) (hab : a ≤ π / 2) :
    |s| * ‖∫ x in a..π / 2, phase s x‖ ≤ 2 * (sin a)⁻¹ := by
  let b := π / 2
  let w := fun x : ℝ ↦ (sin x)⁻¹
  let w' := fun x : ℝ ↦ -cos x / sin x ^ 2
  let k : ℂ := -(s : ℂ) * Complex.I
  let v' := fun x : ℝ ↦ sin x • (k * phase s x)
  have hsc (x : ℝ) (hx : x ∈ uIcc a b) : 0 < sin x ∧ 0 ≤ cos x := by
    rw [uIcc_of_le hab] at hx
    have hx₀ := ha.trans_le hx.1
    have hx₁ : x ≤ π / 2 := hx.2
    exact ⟨sin_pos_of_pos_of_lt_pi hx₀ (by linarith [pi_pos]),
      cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hx₁⟩⟩
  have hw (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt w (w' x) x :=
    (hasDerivAt_sin x).fun_inv (hsc x hx).1.ne'
  have hiw : IntervalIntegrable w' volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuous_cos.neg.continuousOn).div (continuous_sin.pow 2).continuousOn
      (fun x hx ↦ pow_ne_zero _ (hsc x hx).1.ne')
  have hiv : IntervalIntegrable v' volume a b :=
    (continuous_sin.smul (continuous_const.mul (continuous_phase s))).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul hw
    (v' := v') (fun x _ ↦ hasDerivAt_phase s x) hiw hiv
  have hcancel : (∫ x in a..b, w x • v' x) = k * ∫ x in a..b, phase s x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    exact fun x hx ↦ inv_smul_smul₀ (hsc x hx).1.ne' _
  have hvar : ‖∫ x in a..b, w' x • phase s x‖ ≤ w a - w b := by
    calc
      _ ≤ ∫ x in a..b, ‖w' x • phase s x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in a..b, -w' x := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hneg : w' x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hsc x hx).2)
          (sq_nonneg _)
        change ‖w' x • phase s x‖ = -w' x
        rw [norm_smul, norm_phase, mul_one, Real.norm_of_nonpos hneg]
      _ = _ := by rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hw hiw,
          neg_sub]
  have hn (x : ℝ) (hx : x ∈ uIcc a b) : ‖w x • phase s x‖ = w x := by
    rw [norm_smul, norm_phase, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (hsc x hx).1.le)]
  have hk : ‖k‖ = |s| := by simp [k, Real.norm_eq_abs]
  calc
    |s| * ‖∫ x in a..b, phase s x‖ = ‖k * ∫ x in a..b, phase s x‖ := by rw [norm_mul, hk]
    _ = _ := congrArg norm (hcancel.symm.trans hibp)
    _ ≤ ‖w b • phase s b - w a • phase s a‖ + ‖∫ x in a..b, w' x • phase s x‖ := norm_sub_le _ _
    _ ≤ (‖w b • phase s b‖ + ‖w a • phase s a‖) + (w a - w b) :=
      add_le_add (norm_sub_le _ _) hvar
    _ = 2 * (sin a)⁻¹ := by rw [hn a left_mem_uIcc, hn b right_mem_uIcc]; dsimp [w]; ring

/-- Choose the stationary arc by `sin a = 1 / √|s|`. Its length is at most
`(π / 2) / √|s|`, by the chord lower bound for sine. -/
private theorem quadrant {s : ℝ} (hs : 1 ≤ |s|) :
    √|s| * ‖∫ x in 0..π / 2, phase s x‖ ≤ π / 2 + 2 := by
  let t := √|s|
  have ht₁ : 1 ≤ t := one_le_sqrt.mpr hs
  have ht : 0 < t := zero_lt_one.trans_le ht₁
  have ht₂ : t ^ 2 = |s| := sq_sqrt (abs_nonneg s)
  let a := arcsin t⁻¹
  have ha : 0 < a := arcsin_pos.mpr (inv_pos.mpr ht)
  have hab : a ≤ π / 2 := arcsin_le_pi_div_two _
  have hsin : sin a = t⁻¹ := sin_arcsin (by linarith [inv_pos.mpr ht]) (inv_le_one₀ ht |>.mpr ht₁)
  have hlen : t * a ≤ π / 2 := by
    have h := mul_le_sin ha.le hab
    rw [hsin] at h
    field_simp at h
    linarith
  have hsmall : ‖∫ x in 0..a, phase s x‖ ≤ a := by
    simpa using norm_integral_phase_le_length s ha.le
  have hlarge : t * ‖∫ x in a..π / 2, phase s x‖ ≤ 2 := by
    have h := nonstationary s ha hab
    rw [hsin, inv_inv, ← ht₂, pow_two, mul_assoc, mul_comm 2 t] at h
    exact (mul_le_mul_iff_right₀ ht).mp h
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_phase s 0 a)
    (integrable_phase s a (π / 2))]
  calc
    _ ≤ t * (‖∫ x in 0..a, phase s x‖ + ‖∫ x in a..π / 2, phase s x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le
    _ ≤ π / 2 + 2 := by
      rw [mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_left hsmall ht.le).trans hlen) hlarge

/-- Unnormalized cosine integral estimate. Reflection folds the four quadrants onto
`[0, π / 2]`, changing the sign of the frequency on the two with negative cosine. -/
theorem cosineIntegral_decay {s : ℝ} (hs : 1 ≤ s) :
    √s * ‖∫ x in 0..2 * π, phase s x‖ ≤ 2 * π + 8 := by
  let Q := fun t : ℝ ↦ ∫ x in 0..π / 2, phase t x
  have hhalf : (∫ x in π..2 * π, phase s x) = ∫ x in 0..π, phase s x := by
    have h := intervalIntegral.integral_comp_sub_left (phase s) (a := 0) (b := π) (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at h
    simpa only [phase, cos_two_pi_sub] using h.symm
  have hquarter : (∫ x in π / 2..π, phase s x) = Q (-s) := by
    have h := intervalIntegral.integral_comp_sub_left (phase s) (a := 0) (b := π / 2) π
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at h
    simpa only [Q, phase, cos_pi_sub, mul_neg, neg_mul] using h.symm
  have hfull : (∫ x in 0..2 * π, phase s x) = (Q s + Q (-s)) + (Q s + Q (-s)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_phase s 0 π)
      (integrable_phase s π (2 * π)), hhalf,
      ← intervalIntegral.integral_add_adjacent_intervals (integrable_phase s 0 (π / 2))
      (integrable_phase s (π / 2) π), hquarter]
  have hpos : 0 ≤ s := zero_le_one.trans hs
  have h₁ : √s * ‖Q s‖ ≤ π / 2 + 2 := by
    simpa only [abs_of_nonneg hpos, Q] using quadrant (s := s) (by simpa [abs_of_nonneg hpos])
  have h₂ : √s * ‖Q (-s)‖ ≤ π / 2 + 2 := by
    simpa only [abs_neg, abs_of_nonneg hpos, Q] using
      quadrant (s := -s) (by simpa [abs_of_nonneg hpos])
  rw [hfull]
  calc
    _ ≤ √s * ((‖Q s‖ + ‖Q (-s)‖) + (‖Q s‖ + ‖Q (-s)‖)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) (norm_add_le _ _))) (sqrt_nonneg _)
    _ ≤ 2 * π + 8 := by linarith only [h₁, h₂]

end HN.Bessel
