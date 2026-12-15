import Submission.GMData

/-! # Low angular frequencies on a square shell

On a positive-real row the radial weight is proportional to the derivative
of the angle. We compare each lattice cell to its integral and telescope the
endpoint contributions around the four sides of the square.
-/

noncomputable section
namespace E773.GM
open Filter Finset

namespace Low
open Complex (I)

private def phase (j : ℤ) (c x : ℝ) : ℂ :=
  Complex.exp (I * j * (Real.arctan (x/c) : ℂ))

private def density (j : ℤ) (c x : ℝ) : ℂ :=
  ((1 / (c^2+x^2) : ℝ) : ℂ) * phase j c x

private def primitive (j : ℤ) (c x : ℝ) : ℂ := phase j c x / (I * j * c)

private lemma norm_phase (j : ℤ) (c x : ℝ) : ‖phase j c x‖ = 1 := by
  rw [phase, mul_assoc, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  exact Complex.norm_exp_I_mul_ofReal _

private lemma phase_deriv (j : ℤ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (phase j c) (I * j * c * density j c x) x := by
  have ht : HasDerivAt (fun t : ℝ => Real.arctan (t/c)) (c * (1 / (c^2+x^2))) x := by
    convert! ((hasDerivAt_id' x).div_const c).arctan using 1
    field_simp
  convert! (ht.ofReal_comp.const_mul (I * (j:ℂ))).cexp using 1
  simp only [density, phase, Complex.ofReal_mul]
  ring

private lemma primitive_deriv {j : ℤ} (hj : j ≠ 0) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (primitive j c) (density j c x) x := by
  have h : I * j * (c:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hj)) (by exact_mod_cast hc.ne')
  simpa only [mul_div_cancel_left₀ _ h] using! (phase_deriv j hc x).div_const (I * j * (c:ℂ))

private def slope (j : ℤ) (c x : ℝ) : ℂ :=
  ((1 / (c^2+x^2) : ℝ) : ℂ) * (I * j * c - 2 * x) * density j c x

private lemma density_deriv (j : ℤ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (density j c) (slope j c x) x := by
  have hw : HasDerivAt (fun t : ℝ => 1 / (c^2+t^2)) (-(2*x) / (c^2+x^2)^2) x := by
    simpa [one_div] using! (((hasDerivAt_id' x).pow 2).const_add (c^2)).inv
      (show c^2+x^2 ≠ 0 by positivity)
  convert! hw.ofReal_comp.mul (phase_deriv j hc x) using 1
  unfold slope density
  push_cast
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private lemma norm_slope (j : ℤ) {c x : ℝ} (hc : 0 < c) (hx : |x| ≤ c) :
    ‖slope j c x‖ ≤ (|(j:ℝ)| + 2) / c^3 := by
  have hw : 1 / (c^2+x^2) ≤ 1 / c^2 :=
    one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  have ht : ‖I * j * (c:ℂ) - 2 * x‖ ≤ |(j:ℝ)| * c + 2*c := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc, one_mul, Complex.norm_ofNat]
    gcongr
  rw [slope, density, norm_mul, norm_mul, norm_mul, norm_phase, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ ≤ 1 / c^2 * (|(j:ℝ)| * c + 2*c) * (1 / c^2) := by gcongr
    _ = _ := by field_simp

/-- On an interval of length one, the left sample differs from the integral
by at most a bound for the derivative of the integrand. -/
private lemma cell_bound {F f g : ℝ → ℂ} {a B : ℝ}
    (hf : ∀ x, HasDerivAt F (f x) x) (hg : ∀ x, HasDerivAt f (g x) x)
    (hB : 0 ≤ B) (hb : ∀ x ∈ Set.Ico a (a+1), ‖g x‖ ≤ B) :
    ‖f a - (F (a+1) - F a)‖ ≤ B := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hi := hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a+1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) hi
  have h : ‖∫ x in a..a+1, f x - f a‖ ≤ B * |a+1-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by linarith : a ≤ a+1)] at hx
    refine (norm_image_sub_le_of_norm_deriv_le_segment' (fun y _ => (hg y).hasDerivWithinAt)
      hb x ⟨hx.1.le, hx.2⟩).trans ?_
    exact mul_le_of_le_one_right hB (by linarith [hx.2])
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, he,
    intervalIntegral.integral_const, add_sub_cancel_left, one_smul, abs_one, mul_one,
    norm_sub_rev] at h
  exact h

private lemma telescope {c : ℤ} (hc : 0 < c) (f : ℤ → ℂ) :
    ∑ d ∈ Ico (-c) c, (f (d+1) - f d) = f c - f (-c) := by
  have h := sum_Ico_int_sub c.toNat f
  rw [Int.toNat_of_nonneg hc.le, sum_sub_distrib] at h
  rw [sum_sub_distrib, ← neg_sub, h, neg_sub]

private lemma row_integral {j c : ℤ} (hj : j ≠ 0) (hc : 0 < c) :
    ‖(∑ d ∈ Ico (-c) c, density j c d) - (primitive j c c - primitive j c (-c:ℤ))‖ ≤
      2 * (|(j:ℝ)| + 2) / (c:ℝ)^2 := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  rw [← telescope hc (fun d => primitive j c d), ← sum_sub_distrib]
  calc
    _ ≤ ∑ _d ∈ Ico (-c) c, (|(j:ℝ)| + 2) / (c:ℝ)^3 := by
      apply norm_sum_le_of_le
      intro d hd
      rw [Int.cast_add, Int.cast_one]
      refine cell_bound (primitive_deriv hj hc') (density_deriv j hc') (by positivity) ?_
      intro x hx
      have hl : -(c:ℝ) ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
      have hr : (d:ℝ)+1 ≤ c := by exact_mod_cast Int.add_one_le_of_lt (mem_Ico.mp hd).2
      exact norm_slope j hc' (abs_le.mpr ⟨hl.trans hx.1, hx.2.le.trans hr⟩)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Int.card_Ico, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega)]
      push_cast
      field_simp
      ring

private lemma emb_turn (k : ℕ) (x : ZZ) : emb (turn^[k] x) = I^k * emb x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have ht : emb (turn x) = I * emb x := by
      simp only [turn, emb, Int.cast_neg, mul_add, mul_left_comm I (x.2:ℂ), Complex.I_mul_I]
      ring
    rw [Function.iterate_succ_apply, ih, ht, pow_succ, mul_assoc]

private lemma mode_turn (j : ℤ) (k : ℕ) {c : ℤ} (hc : 0 < c) (d : ℤ) :
    Vdc.mode j (emb (turn^[k] (c,d))) = Vdc.mode j (I^k) * phase j c d := by
  have hz : emb (c,d) ≠ 0 := by
    intro h
    exact hc.ne' (by simpa [emb] using congrArg Complex.re h)
  have ha := Vdc.arg_eq (show 0 < (c:ℝ) by exact_mod_cast hc) d
  rw [Complex.ofReal_intCast] at ha
  rw [emb_turn, Vdc.mode_mul j (pow_ne_zero _ Complex.I_ne_zero) hz]
  simp only [Vdc.mode, emb, ha, phase]

private def edge (j c : ℤ) (k : ℕ) : ℂ :=
  Vdc.mode j (emb (turn^[k] (c,-c))) / (I * j * c)

/-- The top corner of each rotated row is the bottom corner of the next. -/
private lemma row_bound {j c : ℤ} (hj : j ≠ 0) (hc : 0 < c) (k : ℕ) :
    ‖(∑ d ∈ Ico (-c) c, modeTerm j (turn^[k] (c,d))) - (edge j c (k+1) - edge j c k)‖ ≤
      2 * (|(j:ℝ)| + 2) / (c:ℝ)^2 := by
  have hterm (d : ℤ) : modeTerm j (turn^[k] (c,d)) = Vdc.mode j (I^k) * density j c d := by
    have hw : ‖emb (turn^[k] (c,d))‖^2 = (c:ℝ)^2 + (d:ℝ)^2 := by
      rw [emb_turn, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.sq_norm]
      simp [emb, Complex.normSq_apply, sq]
    rw [modeTerm, atom, hw, mode_turn j k hc, density, mul_left_comm]
  have h0 : edge j c k = Vdc.mode j (I^k) * primitive j c (-c:ℤ) := by
    rw [edge, mode_turn j k hc, primitive, Complex.ofReal_intCast, mul_div_assoc]
  have h1 : edge j c (k+1) = Vdc.mode j (I^k) * primitive j c c := by
    rw [edge, Function.iterate_succ_apply, show turn (c,-c) = (c,c) by simp [turn],
      mode_turn j k hc, primitive, Complex.ofReal_intCast, mul_div_assoc]
  simp_rw [hterm]
  rw [← mul_sum, h1, h0, ← mul_sub, ← mul_sub, norm_mul, Vdc.norm_mode, one_mul]
  exact row_integral hj hc

private lemma four_rows {j c : ℤ} (hj : j ≠ 0) (hc : 0 < c) :
    ‖∑ k ∈ range 4, ∑ d ∈ Ico (-c) c, modeTerm j (turn^[k] (c,d))‖ ≤
      4 * (2 * (|(j:ℝ)| + 2) / (c:ℝ)^2) := by
  have he : edge j c 4 = edge j c 0 := by simp [edge, turn]
  have h := norm_sum_le_of_le (range 4) (fun k _ => row_bound hj hc k)
  rw [sum_sub_distrib, sum_range_sub, he, sub_self, sub_zero, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

private lemma shell_bound (hs : Sectors) {r : ℕ} (hr : 0 < r) {j : ℤ} (hj : j ≠ 0) :
    ‖modeSum r j‖ ≤ 8 * (|(j:ℝ)| + 2) / (r:ℝ) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [modeSum, hs r hr, sum_comm]
  calc
    _ ≤ ∑ _c ∈ Ico (r:ℤ) (2*r), 4 * (2 * (|(j:ℝ)| + 2) / (r:ℝ)^2) := by
      apply norm_sum_le_of_le
      intro c hc
      have hc' : (r:ℝ) ≤ c := by exact_mod_cast (mem_Ico.mp hc).1
      refine (four_rows hj (show 0 < c by exact_mod_cast hr'.trans_le hc')).trans ?_
      gcongr
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Int.card_Ico, show 2*(r:ℤ) - r = (r:ℤ) by ring,
        Int.toNat_natCast]
      field_simp
      norm_num

end Low

/-- After subtraction of the zero mode, the shell sum is `O(R^(-3/4))`
through angular frequency `R^(1/4)`. -/
theorem lowTotal [Scale] (hs : Sectors) : LowTotal := by
  intro j hj
  have hsmall := (mild_const 24).mul_tiny (tiny_rpowH (show (1/4:ℝ) - 1 < 0 by norm_num))
  refine hsmall.mono (vc_nonneg _) ?_
  to_ev
  filter_upwards [R_pos, hj] with i hr hi
  have hr' : 0 < (R i : ℝ) := by exact_mod_cast hr
  by_cases hz : j i = 0
  · have he : modeSum (R i) 0 = (baseMass (R i) : ℂ) := by
      simp [modeSum, baseMass, modeTerm, Vdc.mode]
    rw [if_pos hz, hz, he, sub_self, norm_zero]
    positivity
  rw [if_neg hz, sub_zero, Real.rpow_sub hr', Real.rpow_one]
  refine (Low.shell_bound hs hr hz).trans ?_
  have h1 : 1 ≤ (R i:ℝ)^(1/4:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R i from hr)) (by norm_num)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hr'.le

end E773.GM
