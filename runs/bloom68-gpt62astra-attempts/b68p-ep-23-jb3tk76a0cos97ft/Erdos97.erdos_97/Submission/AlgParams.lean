import Submission.AlgCircles

/-! Uniform bounds on the carrier parameters and algebraic equations for their radicals.
The bounds hold for every natural `k`, not just the six indices used in the polygon.
They are deliberately coarse and require no interval-table input. -/

namespace E97Cert

private theorem d_pos : 0 < d := by linarith only [three_halves_lt_d]

/-- The maximum `t` has exponent 40; larger exponents only shrink it. -/
theorem tt_bounds (k : ℕ) : 0 < tt k ∧ tt k ≤ 1/1000000000000 := by
  constructor
  · unfold tt; positivity
  · apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact (by norm_num : (1000000000000:ℝ) ≤ 2^40).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : 40 ≤ 40+4*(k-2)))

private noncomputable def sArg (k : ℕ) : ℝ := (tt k)^2/(d*(1+(tt k)^2))

private theorem sArg_bounds (k : ℕ) : 0 < sArg k ∧ 2*sArg k ≤ tt k := by
  obtain ⟨hp, hu⟩ := tt_bounds k
  have hD : 1 ≤ d*(1+(tt k)^2) := by
    nlinarith only [three_halves_lt_d, mul_nonneg d_pos.le (sq_nonneg (tt k))]
  have hC : sArg k ≤ (tt k)^2 := div_le_self (sq_nonneg _) hD
  refine ⟨div_pos (sq_pos_of_pos hp) (zero_lt_one.trans_le hD), ?_⟩
  nlinarith only [hC, mul_nonneg hp.le (show 0 ≤ 1-2*tt k by linarith only [hu])]

theorem ss_bounds (k : ℕ) : 0 < ss k ∧ ss k ≤ 1/1000000000000 := by
  obtain ⟨hc,hC⟩ := sArg_bounds k
  let g := Real.sqrt (1-4*(sArg k)^2)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  change 0 < 2*sArg k/(1+g) ∧ 2*sArg k/(1+g) ≤ _
  exact ⟨div_pos (by linarith only [hc]) (by linarith only [hg]),
    ((div_le_self (by linarith only [hc]) (by linarith only [hg])).trans hC).trans (tt_bounds k).2⟩

/-- The ordinary factors of types `s` and `t` give the same hub radius. -/
theorem ss_ratio (k : ℕ) : ss k/(1+(ss k)^2) = (tt k)^2/(d*(1+(tt k)^2)) := by
  apply hh_ratio (sArg k)
  obtain ⟨hc, hC⟩ := sArg_bounds k
  have hp : 0 ≤ 1-2*sArg k := by linarith only [hC, (tt_bounds k).2]
  nlinarith only [mul_nonneg hp (show 0 ≤ 1+2*sArg k by linarith only [hc])]

/-- On the interval used for every input to `ii`, its denominator is positive
and the square root in its numerator is strictly larger than the input. -/
theorem ii_valid (b : ℝ) (hb : 0 < b ∧ b ≤ 1/8) :
    0 < 1-d*b ∧ b^2 < d*b*(1+b^2)-3*b^2 := by
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right d_lt_two.le hb.1.le, hb.2]
  · have hp : 0 < d*(1+b^2)-4*b := by
      nlinarith only [mul_nonneg d_pos.le (sq_nonneg b), three_halves_lt_d, hb.2]
    nlinarith only [mul_pos hb.1 hp]

/-- A single square-root bound handles both the primary and iterated uses of `ii`. -/
private theorem ii_bounds_of {b C : ℝ} (hb : 0 < b ∧ b ≤ 1/8) (hC : 0 < C)
    (hs : 16*b ≤ C^2) : 0 < ii b ∧ ii b ≤ C := by
  obtain ⟨hD,hR⟩ := ii_valid b hb
  have hD' : 1/2 ≤ 1-d*b := by
    nlinarith only [mul_le_mul_of_nonneg_right d_lt_two.le hb.1.le, hb.2]
  have h1 : (1:ℝ)+b^2 ≤ 2 := by
    nlinarith only [(sq_le_sq₀ hb.1.le (by norm_num : (0:ℝ) ≤ 1/8)).mpr hb.2]
  have hb2 : d*b ≤ 2*b := mul_le_mul_of_nonneg_right d_lt_two.le hb.1.le
  have h4 : d*b*(1+b^2)-3*b^2 ≤ 4*b := by
    have h := mul_le_mul hb2 h1 (by positivity) (mul_nonneg (by norm_num) hb.1.le)
    nlinarith only [h, sq_nonneg b]
  have hl := (Real.lt_sqrt hb.1.le).2 hR
  have hu : Real.sqrt (d*b*(1+b^2)-3*b^2) ≤ C/2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [hC], by nlinarith only [h4, hs]⟩
  refine ⟨div_pos (sub_pos.mpr hl) hD, (div_le_iff₀ hD).2 ?_⟩
  linarith only [hu, hb.1, mul_le_mul_of_nonneg_left hD' hC.le]

private theorem small_of_tiny {b : ℝ} (hb : 0 < b ∧ b ≤ 1/1000000000000) :
    0 < b ∧ b ≤ 1/8 := ⟨hb.1, hb.2.trans (by norm_num)⟩

private theorem ii_bounds_tiny {b : ℝ} (hb : 0 < b ∧ b ≤ 1/1000000000000) :
    0 < ii b ∧ ii b ≤ 1/100000 :=
  ii_bounds_of (small_of_tiny hb) (by norm_num) (by linarith only [hb.2])

theorem ii_tt_bounds (k : ℕ) : 0 < ii (tt k) ∧ ii (tt k) ≤ 1/100000 :=
  ii_bounds_tiny (tt_bounds k)

theorem ii_ss_bounds (k : ℕ) : 0 < ii (ss k) ∧ ii (ss k) ≤ 1/100000 :=
  ii_bounds_tiny (ss_bounds k)

theorem ii_ii_tt_bounds (k : ℕ) : 0 < ii (ii (tt k)) ∧ ii (ii (tt k)) ≤ 1/32 := by
  obtain ⟨hp,hu⟩ := ii_tt_bounds k
  exact ii_bounds_of ⟨hp, hu.trans (by norm_num)⟩ (by norm_num) (by linarith only [hu])

/-- The exact quadratic equation selecting the opposite-hand witness. -/
theorem ii_poly (b : ℝ) (hb : 0 < b ∧ b ≤ 1/8) :
    (1-d*b)*(ii b)^2 + 2*b*ii b + b^2 - d*b = 0 := by
  obtain ⟨hD,hR⟩ := ii_valid b hb
  let g := Real.sqrt (d*b*(1+b^2)-3*b^2)
  have hg : g^2 = d*b*(1+b^2)-3*b^2 := Real.sq_sqrt ((sq_nonneg b).trans hR.le)
  have e : (1-d*b)*ii b+b = g := by unfold ii; change (1-d*b)*((g-b)/(1-d*b))+b = g; field_simp; ring
  have e₂ : ((1-d*b)*ii b+b)^2 = g^2 := congrArg (fun x : ℝ => x^2) e
  have h : (1-d*b)*((1-d*b)*(ii b)^2 + 2*b*ii b + b^2 - d*b) = 0 := by
    linear_combination e₂ + hg + b^2*d_sq
  exact (mul_eq_zero.mp h).resolve_left hD.ne'

end E97Cert
