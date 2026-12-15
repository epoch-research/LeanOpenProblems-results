import Submission.GPY.LargeSieveMatrix

/-!
# Elementary exponential-sum kernel bounds

For a real frequency `t`, `phase t` is `exp(2πit)`.  On the unit interval,
the absolute norm of a geometric exponential sum is bounded by the reciprocal
of the circular distance to an integer.  This is an elementary input to a
large-sieve row-sum estimate, not a distribution theorem.
-/

open Finset
open scoped BigOperators

namespace GPY.ExponentialKernel

/-- The unit-circle exponential `e(t) = exp(2πit)`. -/
noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_neg (t : ℝ) : phase (-t) = (starRingEnd ℂ) (phase t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  push_cast
  ring

theorem phase_sub (s t : ℝ) : phase (s - t) = phase s * (starRingEnd ℂ) (phase t) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal (2 * Real.pi * t)

theorem phase_nat_mul (t : ℝ) (n : ℕ) : phase (t * n) = phase t ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Circular distance to the nearest integer, for arguments in `[-1,1]`. -/
noncomputable def circleDistance (t : ℝ) : ℝ := min |t| (1 - |t|)

theorem circleDistance_nonneg {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ circleDistance t := by
  unfold circleDistance
  exact le_min (abs_nonneg _) (sub_nonneg.mpr ht)

theorem circleDistance_neg (t : ℝ) : circleDistance (-t) = circleDistance t := by
  simp [circleDistance]

/-- Jordan's sine bound in a convenient normalization. -/
theorem two_mul_le_abs_sin_pi_mul {v : ℝ} (hv0 : 0 ≤ v) (hvhalf : v ≤ 1 / 2) :
    2 * v ≤ |Real.sin (Real.pi * v)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg : |Real.pi * v| ≤ Real.pi / 2 := by
    rw [abs_of_nonneg (mul_nonneg hpi.le hv0)]
    nlinarith
  have hs := Real.mul_abs_le_abs_sin harg
  rw [abs_of_nonneg (mul_nonneg hpi.le hv0)] at hs
  have hcancel : 2 / Real.pi * (Real.pi * v) = 2 * v := by
    field_simp
  simpa only [hcancel] using hs

/-- The sine of `πt` is bounded below by twice the circular distance, for
`|t| ≤ 1`. -/
theorem two_circleDistance_le_abs_sin {t : ℝ} (ht : |t| ≤ 1) :
    2 * circleDistance t ≤ |Real.sin (Real.pi * t)| := by
  have hu : 0 ≤ |t| := abs_nonneg _
  have hsin : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * |t|)| := by
    by_cases ht0 : 0 ≤ t
    · rw [abs_of_nonneg ht0]
    · rw [abs_of_neg (lt_of_not_ge ht0), mul_neg, Real.sin_neg, abs_neg]
  rw [hsin]
  by_cases hh : |t| ≤ 1 / 2
  · have hmin : circleDistance t = |t| := by
      unfold circleDistance
      exact min_eq_left (by linarith)
    rw [hmin]
    exact two_mul_le_abs_sin_pi_mul hu hh
  · have hv : 0 ≤ 1 - |t| := by linarith
    have hvhalf : 1 - |t| ≤ 1 / 2 := by linarith
    have hmin : circleDistance t = 1 - |t| := by
      unfold circleDistance
      exact min_eq_right (by linarith)
    rw [hmin]
    have h := two_mul_le_abs_sin_pi_mul hv hvhalf
    have heq : Real.sin (Real.pi * (1 - |t|)) = Real.sin (Real.pi * |t|) := by
      rw [show Real.pi * (1 - |t|) = Real.pi - Real.pi * |t| by ring, Real.sin_pi_sub]
    simpa only [heq] using h

/-- A lower bound for the chord `|e(t)-1|`. -/
theorem four_circleDistance_le_phase_sub_one {t : ℝ} (ht : |t| ≤ 1) :
    4 * circleDistance t ≤ ‖phase t - 1‖ := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * t)
  change ‖phase t - 1‖ = ‖2 * Real.sin ((2 * Real.pi * t) / 2)‖ at h
  rw [show (2 * Real.pi * t) / 2 = Real.pi * t by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at h
  have hs := two_circleDistance_le_abs_sin ht
  linarith

/-- The geometric sum of the first `N` exponential phases. -/
noncomputable def exponentialSum (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, phase (t * n)

theorem exponentialSum_eq_geom (N : ℕ) (t : ℝ) :
    exponentialSum N t = ∑ n ∈ Finset.range N, phase t ^ n := by
  simp only [exponentialSum, phase_nat_mul]

theorem norm_exponentialSum_le (N : ℕ) (t : ℝ) : ‖exponentialSum N t‖ ≤ N := by
  unfold exponentialSum
  calc
    _ ≤ ∑ n ∈ Finset.range N, ‖phase (t * n)‖ := norm_sum_le _ _
    _ = N := by simp [phase_norm]

/-- Geometric cancellation at a nonzero circular distance. -/
theorem norm_exponentialSum_le_inv_distance (N : ℕ) {t : ℝ}
    (ht : |t| ≤ 1) (hpos : 0 < circleDistance t) :
    ‖exponentialSum N t‖ ≤ 1 / (2 * circleDistance t) := by
  have hg := geom_sum_mul (phase t) N
  rw [← exponentialSum_eq_geom N t] at hg
  have hnum : ‖phase t ^ N - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖phase t ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, phase_norm]; norm_num
  have hgeom : ‖exponentialSum N t‖ * ‖phase t - 1‖ ≤ 2 := by
    rw [← norm_mul, hg]
    exact hnum
  have hchord := four_circleDistance_le_phase_sub_one ht
  have hmul := mul_le_mul_of_nonneg_left hchord (norm_nonneg (exponentialSum N t))
  apply (le_div_iff₀ (by positivity : 0 < 2 * circleDistance t)).2
  nlinarith

#print axioms phase_sub
#print axioms phase_nat_mul
#print axioms four_circleDistance_le_phase_sub_one
#print axioms norm_exponentialSum_le_inv_distance

end GPY.ExponentialKernel
