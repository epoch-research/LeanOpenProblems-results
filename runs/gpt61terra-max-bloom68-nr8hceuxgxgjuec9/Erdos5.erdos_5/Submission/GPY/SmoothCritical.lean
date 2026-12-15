import Submission.GPY.SmoothApproximation
import Submission.GPY.Parameters

/-!
# Highly vanishing polynomial models retain the GPY critical coefficient

The beta model is stable under the high-order smoothing from
`SmoothApproximation`.  For every positive window parameter, one can choose
`k, ell, δ` and then any requested vanishing order `q`, followed by a finite
`N`, so that the smoothed model mass is positive and its full GPY leading
coefficient is positive.  This is a model calculation, not yet a theorem on
prime gaps or on the moments of the corresponding modified divisor weights.
-/

open Complex Real Finset Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 6000000
namespace GPY.SmoothCritical
open GPY.SmoothApproximation GPY.BetaConstants GPY.LocalScaling GPY.Parameters

/-- An integral over the closed unit interval agrees with the oriented
interval integral. -/
theorem integral_unitInterval (f : ℝ → ℝ) :
    (∫ y : ℝ in Set.Icc 0 1, f y) = ∫ y : ℝ in (0 : ℝ)..1, f y := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

/-- The unsmoothed mass beta model is the original GPY point-mass constant. -/
theorem massModel_base_eq (k ell : ℕ) (hk : 0 < k) :
    massModel k (baseDerivative ell) = pointMassConstant k ell := by
  let φ : ℝ → ℝ := fun x => x ^ (k - 1) * (1 - x) ^ (ell + ell) /
    (((k - 1).factorial : ℝ) * (ell.factorial : ℝ) * (ell.factorial : ℝ))
  unfold massModel
  rw [integral_unitInterval]
  calc
    _ = ∫ y : ℝ in (0 : ℝ)..1, φ (1 - y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp [φ, betaWeight, baseDerivative]
      rw [show (1 : ℝ) - (1 - y) = y by ring, pow_add]
      ring
    _ = ∫ x : ℝ in (0 : ℝ)..1, φ x := by
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ)) φ 1)
    _ = pointMassConstant k ell := by
      simpa only [φ, one_pow, mul_one] using mass_kernel k ell hk 1 (by norm_num)

/-- The unsmoothed inside beta model is the original GPY inside constant. -/
theorem insideModel_base_eq (k ell : ℕ) (hk : 2 ≤ k) :
    insideModel k (basePrimitive ell) = pointInsideConstant k ell := by
  let φ : ℝ → ℝ := fun x => x ^ ((k - 1) - 1) * (1 - x) ^ ((ell + 1) + (ell + 1)) /
    ((((k - 1) - 1).factorial : ℝ) * ((ell + 1).factorial : ℝ) *
      ((ell + 1).factorial : ℝ))
  unfold insideModel
  rw [integral_unitInterval]
  calc
    _ = ∫ y : ℝ in (0 : ℝ)..1, φ (1 - y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp [φ, betaWeight, basePrimitive]
      rw [show (1 : ℝ) - (1 - y) = y by ring, pow_add,
        show k - 1 - 1 = k - 2 by omega]
      ring
    _ = ∫ x : ℝ in (0 : ℝ)..1, φ x := by
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ)) φ 1)
    _ = pointInsideConstant k ell := by
      simpa only [φ, one_pow, mul_one] using inside_kernel k ell hk 1 (by norm_num)

/-- Parameter selection with `k ≥ 2`, suitable for the nondegenerate inside
beta integral. -/
theorem choose_large_parameters (eta : ℝ) (heta : 0 < eta) :
    ∃ k ell : ℕ, ∃ δ : ℝ,
      2 ≤ k ∧ 0 < ell ∧ 0 < δ ∧ δ < 1 / 4 ∧
      0 < eta + coefficient k ell * (1 / 4 - δ) - 1 := by
  obtain ⟨ell, hell⟩ := exists_nat_gt (max (20 / eta) 2)
  have hell20 : 20 / eta < (ell : ℝ) := (le_max_left _ _).trans_lt hell
  have hell2R : (2 : ℝ) < ell := (le_max_right _ _).trans_lt hell
  have hell2 : 2 ≤ ell := by exact_mod_cast hell2R.le
  have hellpos : 0 < ell := by omega
  have hellposR : (0 : ℝ) < ell := by exact_mod_cast hellpos
  have hk2 : 2 ≤ ell ^ 2 := hell2.trans (Nat.le_self_pow (by norm_num) ell)
  let δ : ℝ := min (eta / 16) (1 / 8)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδeta : δ ≤ eta / 16 := min_le_left _ _
  have hδsmall : δ ≤ 1 / 8 := min_le_right _ _
  have hδquarter : δ < 1 / 4 := by linarith
  have hell_eta : (20 : ℝ) < eta * ell := by
    simpa [mul_comm] using (div_lt_iff₀ heta).mp hell20
  have hten : 10 / (ell : ℝ) < eta / 2 := by
    apply (div_lt_iff₀ hellposR).2
    nlinarith
  have hc := criticalFactor_gt_four_sub (ell : ℝ) hellposR
  rw [← coefficient_square] at hc
  have hcoef := coefficient_nonneg_lt_four (ell ^ 2) ell
  have hmul : coefficient (ell ^ 2) ell * δ ≤ 4 * δ :=
    mul_le_mul_of_nonneg_right hcoef.2.le hδpos.le
  refine ⟨ell ^ 2, ell, δ, hk2, hellpos, hδpos, hδquarter, ?_⟩
  nlinarith

/-- For every positive logarithmic window, the beta model can be smoothed to
*any* prescribed vanishing order without losing strict GPY positivity.  The
outside-shift `eta * mass` term is included; the expression therefore
really is the critical coefficient relevant to a zero normalized gap. -/
theorem exists_high_vanishing_positive_model (eta : ℝ) (heta : 0 < eta) :
    ∃ k ell : ℕ, ∃ δ : ℝ,
      2 ≤ k ∧ 0 < ell ∧ 0 < δ ∧ δ < 1 / 4 ∧
      ∀ q : ℕ, ∃ N : ℕ,
        0 < massModel k (smoothDerivative ell q N) ∧
        0 < eta * massModel k (smoothDerivative ell q N) +
          (1 / 4 - δ) * (k : ℝ) * insideModel k (smoothPrimitive ell q N) -
          massModel k (smoothDerivative ell q N) := by
  obtain ⟨k, ell, δ, hk, hell, hδ, hδq, hlead⟩ := choose_large_parameters eta heta
  refine ⟨k, ell, δ, hk, hell, hδ, hδq, ?_⟩
  intro q
  have hM0 : 0 < pointMassConstant k ell := pointMassConstant_pos k ell
  have hcritical : 0 < eta * pointMassConstant k ell +
      (1 / 4 - δ) * (k : ℝ) * pointInsideConstant k ell - pointMassConstant k ell := by
    have heq : eta * pointMassConstant k ell +
        (1 / 4 - δ) * (k : ℝ) * pointInsideConstant k ell - pointMassConstant k ell =
        pointMassConstant k ell * (eta + coefficient k ell * (1 / 4 - δ) - 1) := by
      calc
        _ = eta * pointMassConstant k ell + (1 / 4 - δ) *
            ((k : ℝ) * pointInsideConstant k ell) - pointMassConstant k ell := by ring
        _ = eta * pointMassConstant k ell + (1 / 4 - δ) *
            (pointMassConstant k ell * coefficient k ell) - pointMassConstant k ell := by
              rw [mul_pointInsideConstant]
        _ = _ := by ring
    rw [heq]
    exact mul_pos hM0 hlead
  have hmass : Tendsto (fun N : ℕ => massModel k (smoothDerivative ell q N)) atTop
      (𝓝 (pointMassConstant k ell)) := by
    rw [← massModel_base_eq k ell (by omega)]
    exact tendsto_massModel k ell q hell
  have hin : Tendsto (fun N : ℕ => insideModel k (smoothPrimitive ell q N)) atTop
      (𝓝 (pointInsideConstant k ell)) := by
    rw [← insideModel_base_eq k ell hk]
    exact tendsto_insideModel k ell q hell
  have hlim : Tendsto (fun N : ℕ => eta * massModel k (smoothDerivative ell q N) +
      (1 / 4 - δ) * (k : ℝ) * insideModel k (smoothPrimitive ell q N) -
      massModel k (smoothDerivative ell q N)) atTop
      (𝓝 (eta * pointMassConstant k ell +
        (1 / 4 - δ) * (k : ℝ) * pointInsideConstant k ell - pointMassConstant k ell)) := by
    exact ((hmass.const_mul eta).add (hin.const_mul ((1 / 4 - δ) * (k : ℝ)))).sub hmass
  obtain ⟨N, hNm, hNl⟩ := (hmass.eventually (Ioi_mem_nhds hM0) |>.and
    (hlim.eventually (Ioi_mem_nhds hcritical))).exists
  exact ⟨N, hNm, hNl⟩

#print axioms integral_unitInterval
#print axioms massModel_base_eq
#print axioms insideModel_base_eq
#print axioms choose_large_parameters
#print axioms exists_high_vanishing_positive_model
end GPY.SmoothCritical
