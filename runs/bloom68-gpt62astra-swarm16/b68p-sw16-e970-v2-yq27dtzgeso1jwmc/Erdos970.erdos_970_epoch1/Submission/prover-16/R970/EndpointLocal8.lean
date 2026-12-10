import FormalConjecturesUtil

/-! # Local estimates for the endpoint kernel -/

namespace Erdos970.EndpointLocal8

/-- Reflect the second half of the unit interval before applying Jordan's inequality. -/
private lemma two_mul_min_le_sin {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    2 * min s (1 - s) ≤ Real.sin (Real.pi * s) := by
  have half (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) : 2 * u ≤ Real.sin (Real.pi * u) := by
    calc
      2 * u = 2 / Real.pi * (Real.pi * u) := by
        rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
      _ ≤ _ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hu) (by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hu' Real.pi_pos.le)
  rcases le_total s (1 - s) with h | h
  · rw [min_eq_left h]
    exact half s hs (by linarith)
  · rw [min_eq_right h, ← Real.sin_pi_sub (Real.pi * s), ← mul_one_sub]
    exact half (1 - s) (sub_nonneg.mpr hs1) (by linarith)

private lemma chord_lower {t : ℝ} (ht : |t| ≤ 1) :
    4 * min |t| (1 - |t|) ≤ ‖1 - Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))‖ := by
  have hπ : |Real.pi * t| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht Real.pi_pos.le
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.abs_sin_eq_sin_abs_of_abs_le_pi hπ,
    abs_mul, abs_of_pos Real.pi_pos]
  linarith only [two_mul_min_le_sin (abs_nonneg t) ht]

/-- Off the diagonal and its translates by one, the normalized squared geometric sum is small. -/
theorem kernel_small (D : ℕ) (hD : 0 < D) (x y δ : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hd : 0 < δ) (h1 : δ ≤ |x - y|) (h2 : |x - y| ≤ 1 - δ) :
    ‖∑ u ∈ Finset.range D, (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ))) ^ u‖ ^ 2 /
        (D : ℝ) ^ 2 ≤ 1 / ((D : ℝ) ^ 2 * δ ^ 2) := by
  let z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ))
  let S : ℂ := ∑ u ∈ Finset.range D, z ^ u
  have ht : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith only [hx, hy1], by linarith only [hy, hx1]⟩
  have hm : δ ≤ min |x - y| (1 - |x - y|) := le_min h1 (by linarith only [h2])
  have hgap : 2 * δ ≤ ‖1 - z‖ := calc
    2 * δ ≤ 4 * min |x - y| (1 - |x - y|) := by linarith only [hm, hd]
    _ ≤ _ := chord_lower ht
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hnum : ‖1 - z ^ D‖ ≤ 2 := by
    simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (z ^ D)
  have hgeom : ‖S‖ * ‖1 - z‖ = ‖1 - z ^ D‖ := by
    rw [← norm_mul, show S * (1 - z) = 1 - z ^ D from geom_sum_mul_neg z D]
  have hS : ‖S‖ ≤ 1 / δ := by
    apply (le_div_iff₀ hd).mpr
    have h : ‖S‖ * (2 * δ) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hgap (norm_nonneg S)).trans (hgeom.le.trans hnum)
    linarith only [h]
  calc
    ‖S‖ ^ 2 / (D : ℝ) ^ 2 ≤ (1 / δ) ^ 2 / (D : ℝ) ^ 2 :=
      (div_le_div_iff_of_pos_right (pow_pos (Nat.cast_pos.mpr hD) 2)).mpr
        (pow_le_pow_left₀ (norm_nonneg S) hS 2)
    _ = _ := by rw [div_pow, one_pow, div_div, mul_comm (δ ^ 2)]

/-- Integer Fourier phases are unchanged by passing to the fractional part. -/
theorem e_fract (k : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) * Int.fract x) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ)) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-(k * ⌊x⌋), ?_⟩
  rw [Int.fract]
  push_cast
  ring

end Erdos970.EndpointLocal8
