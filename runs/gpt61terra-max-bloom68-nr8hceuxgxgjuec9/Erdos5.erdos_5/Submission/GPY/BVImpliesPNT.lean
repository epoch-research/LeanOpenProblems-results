import Submission.GPY.BVStandard

/-!
# The BV hypothesis already contains the prime number theorem

The modulus `q=1` in the explicit endpoint discrepancy is the ordinary
Chebyshev `θ` error.  This file formally derives `θ(x)/x → 1` from the
`GPYMaxBV` proposition, even using only one logarithmic saving.
It makes a concrete lower-level obstruction visible: the BV input is at
least as strong as the prime number theorem.
-/

open Filter Real Finset
open scoped BigOperators Topology

namespace GPY.BVImpliesPNT

open GPY.Detector GPY.BVEndpoint GPY.BVQuantitative GPY.BVStandard
open GPY.ScaleBounds GPY.Bridge GPY.PrimeAsymptoticReduction

/-- At modulus 1 the endpoint prime-log sum is Chebyshev's `θ`. -/
theorem thetaPrefix_one_eq_chebyshev (X : ℕ) :
    thetaPrefix X 1 0 = Chebyshev.theta (X : ℝ) := by
  simp [thetaPrefix, Chebyshev.theta, Detector.theta, Finset.sum_filter, Nat.mod_one]

/-- Thus the endpoint discrepancy at modulus 1 is exactly `θ(X)-X`. -/
theorem endpointError_one_eq (X : ℕ) :
    endpointError X 1 0 = Chebyshev.theta (X : ℝ) - (X : ℝ) := by
  simp [endpointError, thetaPrefix_one_eq_chebyshev]

/-- Even the restricted GPY form of maximal BV implies the prime number
theorem in Chebyshev's `θ` formulation, first along natural endpoints. -/
theorem tendsto_chebyshev_theta_nat_of_GPYMaxBV (hBV : GPYMaxBV) :
    Tendsto (fun X : ℕ => Chebyshev.theta (X : ℝ) / (X : ℝ)) atTop (𝓝 1) := by
  let δ : ℝ := 1 / 8
  have hδ : 0 < δ := by dsimp [δ]; norm_num
  have hδq : δ < 1 / 4 := by dsimp [δ]; norm_num
  have hlevel := tendsto_log_level_atTop δ hδq
  have hinv : Tendsto (fun X : ℕ => (logScale X)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_logScale_atTop
  have hevent : ∀ᶠ X : ℕ in atTop,
      |Chebyshev.theta (X : ℝ) / (X : ℝ) - 1| ≤ (logScale X)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1, hlevel.eventually_ge_atTop 1,
      hBV δ hδ hδq 1] with X hX hlog hsum
    have hR1 : 1 ≤ level δ X := by
      by_contra hn
      have hR0 : level δ X = 0 := by omega
      rw [hR0] at hlog
      norm_num at hlog
    have hq : 1 ∈ Finset.Icc 1 (level δ X ^ 2) := by
      apply Finset.mem_Icc.mpr
      constructor
      · exact le_rfl
      · exact one_le_pow₀ hR1
    have hsingle : endpointMax (3 * X) 1 ≤
        ∑ q ∈ Finset.Icc 1 (level δ X ^ 2), endpointMax (3 * X) q :=
      Finset.single_le_sum (fun q hq => endpointMax_nonneg (3 * X) q) hq
    have he : |endpointError X 1 0| ≤ endpointMax (3 * X) 1 := by
      apply endpointError_le_max (3 * X) 1 X 0
      · omega
      · norm_num
      · simp
    rw [endpointError_one_eq] at he
    have htheta : |Chebyshev.theta (X : ℝ) - (X : ℝ)| ≤
        (X : ℝ) / logScale X := by
      simpa using he.trans (hsingle.trans hsum)
    have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hd := div_le_div_of_nonneg_right htheta hXp.le
    have hL : 0 < logScale X := by have := logScale_ge_one X; linarith
    have heq : (X : ℝ) / logScale X / (X : ℝ) = (logScale X)⁻¹ := by
      field_simp
    rw [heq] at hd
    have heq' : Chebyshev.theta (X : ℝ) / (X : ℝ) - 1 =
        (Chebyshev.theta (X : ℝ) - (X : ℝ)) / (X : ℝ) := by field_simp
    rw [heq', abs_div, abs_of_pos hXp]
    exact hd
  have hdiff : Tendsto (fun X : ℕ => Chebyshev.theta (X : ℝ) / (X : ℝ) - 1)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) hevent hinv
  have hsum := hdiff.add_const 1
  simpa using hsum

/-- The real-endpoint version is the usual `θ(x) ∼ x` formulation of the
prime number theorem. -/
theorem tendsto_chebyshev_theta_of_GPYMaxBV (hBV : GPYMaxBV) :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hnat := (tendsto_chebyshev_theta_nat_of_GPYMaxBV hBV).comp
    (tendsto_nat_floor_atTop (α := ℝ))
  have hfloor := (tendsto_nat_floor_div_atTop (R := ℝ))
  have hmul := hnat.mul hfloor
  simp only [one_mul, Function.comp_def] at hmul
  apply hmul.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hfloorpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
    have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  rw [Chebyshev.theta_eq_theta_coe_floor x]
  field_simp

/-- The standard power-level BV proposition also implies the PNT. -/
theorem tendsto_chebyshev_theta_of_powerLevelEndpointBV
    (hBV : PowerLevelEndpointBV) :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) :=
  tendsto_chebyshev_theta_of_GPYMaxBV (gpyMaxBV_of_powerLevelEndpointBV hBV)

#print axioms thetaPrefix_one_eq_chebyshev
#print axioms endpointError_one_eq
#print axioms tendsto_chebyshev_theta_nat_of_GPYMaxBV
#print axioms tendsto_chebyshev_theta_of_GPYMaxBV
#print axioms tendsto_chebyshev_theta_of_powerLevelEndpointBV

end GPY.BVImpliesPNT
