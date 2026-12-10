import Submission.E97PairDefs

/-! # Strict macro separation of the three consecutive powers of `pairU` -/

namespace E97

private theorem macro_u_re (Y : ℝ) : (pairU Y).re = -1 / 2 := by
  norm_num [pairU, Complex.div_re]

private theorem macro_u_im (Y : ℝ) : (pairU Y).im = Y := by
  norm_num [pairU, Complex.div_im]

theorem pairU_ne_zero (Y : ℝ) : pairU Y ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [macro_u_re] at this

theorem pairN_ne_zero (Y : ℝ) : pairN Y ≠ 0 := by
  intro h
  simpa [pairN, -Complex.ofReal_div] using congrArg Complex.re h

private theorem macro_real_div_neg {a : ℝ} {z : ℂ} (h : a * z.re < 0) :
    ((a : ℂ) / z).re < 0 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  simpa [Complex.div_re] using div_neg_of_neg_of_pos h (Complex.normSq_pos.mpr hz)

/-- The four nonzero relative level displacements all lie strictly behind the
normal at the reference level. -/
theorem macro_neg (Y : ℝ) (hY : 1 < Y) (r : ℤ)
    (hr : r = 1 ∨ r = 2 ∨ r = -1 ∨ r = -2) :
    ((pairU Y ^ r - 1) / pairN Y).re < 0 := by
  let u := pairU Y
  let N := pairN Y
  let c := pairM Y + 1 / 2
  change ((u ^ r - 1) / N).re < 0
  have hu : u ≠ 0 := pairU_ne_zero Y
  have hN : N ≠ 0 := pairN_ne_zero Y
  have hc : 0 < c := by dsimp [c, pairM]; positivity
  have hu₁ : u.re = -1 / 2 := macro_u_re Y
  have hu₂ : u.im = Y := macro_u_im Y
  have hN₁ : N.re = 1 := by simp [N, pairN, -Complex.ofReal_div]
  have hN₂ : N.im = Y / c := by simp [N, pairN, c, -Complex.ofReal_div]
  -- This factorization reduces every ratio to a real scalar divided by
  -- one of `1`, `u+1`, `u*(u+1)`, and `u²`.
  have hfac : (c : ℂ) * N = 1 - u ^ 2 := by
    apply Complex.ext
    · simp [pow_two, hN₁, hu₁, hu₂, c, pairM]; ring
    · simp [pow_two, hN₂, hu₁, hu₂]; field_simp [hc.ne']; ring
  have hp : 0 < (u + 1).re := by norm_num [hu₁]
  have hp' : u + 1 ≠ 0 := by intro h; simp [h] at hp
  rcases hr with rfl | rfl | rfl | rfl
  · have H : (u - 1) / N = -(c : ℂ) / (u + 1) := by
      apply (div_eq_div_iff hN hp').2
      linear_combination hfac
    rw [zpow_one, H, ← Complex.ofReal_neg]
    exact macro_real_div_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hp)
  · have H : (u ^ 2 - 1) / N = -(c : ℂ) := by
      apply (div_eq_iff hN).2
      linear_combination hfac
    rw [zpow_ofNat, H, Complex.neg_re, Complex.ofReal_re]
    exact neg_lt_zero.mpr hc
  · have H : (u⁻¹ - 1) / N = (c : ℂ) / (u * (u + 1)) := by
      apply (div_eq_div_iff hN (mul_ne_zero hu hp')).2
      rw [hfac]
      field_simp [hu]; ring
    rw [zpow_neg_one, H]
    apply macro_real_div_neg ∘ mul_neg_of_pos_of_neg hc
    simp [hu₁, hu₂]; nlinarith [sq_nonneg Y]
  · have H : ((u ^ 2)⁻¹ - 1) / N = (c : ℂ) / u ^ 2 := by
      apply (div_eq_div_iff hN (pow_ne_zero _ hu)).2
      rw [hfac]
      field_simp [hu]
    rw [zpow_neg, zpow_ofNat, H]
    apply macro_real_div_neg ∘ mul_neg_of_pos_of_neg hc
    simp [pow_two, hu₁, hu₂]; nlinarith [sq_nonneg (Y - 1)]

end E97
