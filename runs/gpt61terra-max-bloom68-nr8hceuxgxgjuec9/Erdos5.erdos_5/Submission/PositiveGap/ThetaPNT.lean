import Submission.GPY.ZetaContourControl

/-!
# Theta prime number theorem from the local quantitative psi estimate

Only the principal zeta-contour PNT is used here.  No distribution of primes
in progressions, Bombieri--Vinogradov, or small-gap theorem is used.
-/

open Filter Real
open scoped Topology
set_option maxHeartbeats 8000000

namespace PositiveGap.ThetaPNT

open GPY.ScaleBounds GPY.PrimeAsymptoticReduction

/-- The quantitative PNT for `psi` implies the usual qualitative ratio. -/
theorem psi_ratio :
    Tendsto (fun X : ℕ => Chebyshev.psi (X : ℝ) / (X : ℝ)) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbound⟩ := GPY.ZetaContourControl.quantitativePNT 1
  have hinv : Tendsto (fun X : ℕ => (logScale X)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_logScale_atTop
  have hupper : Tendsto (fun X : ℕ => C * (logScale X)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul C
  have hevent : ∀ᶠ X : ℕ in atTop,
      |Chebyshev.psi (X : ℝ) / (X : ℝ) - 1| ≤ C * (logScale X)⁻¹ := by
    filter_upwards [hbound, eventually_ge_atTop 1] with X hbound hX
    have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hL : 0 < logScale X := by have := logScale_ge_one X; linarith
    have hbd : |Chebyshev.psi (X : ℝ) - (X : ℝ)| ≤ C * (X : ℝ) / logScale X := by
      simpa only [pow_one] using hbound
    have habs : |Chebyshev.psi (X : ℝ) / (X : ℝ) - 1| =
        |Chebyshev.psi (X : ℝ) - (X : ℝ)| / (X : ℝ) := by
      rw [show Chebyshev.psi (X : ℝ) / (X : ℝ) - 1 =
        (Chebyshev.psi (X : ℝ) - (X : ℝ)) / (X : ℝ) by field_simp,
        abs_div, abs_of_pos hx]
    rw [habs]
    calc
      _ ≤ (C * (X : ℝ) / logScale X) / (X : ℝ) := div_le_div_of_nonneg_right hbd hx.le
      _ = C * (logScale X)⁻¹ := by field_simp
  have hdiff : Tendsto (fun X : ℕ => Chebyshev.psi (X : ℝ) / (X : ℝ) - 1) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) hevent hupper
  have h := hdiff.add_const 1
  simpa using h

/-- The difference contributed by higher prime powers is negligible. -/
theorem psi_sub_theta_ratio :
    Tendsto (fun X : ℕ => (Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ)) / (X : ℝ))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun X : ℕ => 2 * (logScale X / Real.sqrt (X : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_logScale_pow_div_sqrt 1).const_mul 2
  apply squeeze_zero'
  · filter_upwards [] with X
    exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (Nat.cast_nonneg X)
  · filter_upwards [eventually_ge_atTop 1] with X hX
    let x : ℝ := X
    let r : ℝ := Real.sqrt x
    have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
    have hr : 0 < r := Real.sqrt_pos.mpr hx
    have hrsq : r ^ 2 = x := Real.sq_sqrt hx.le
    have hlog : 0 ≤ Real.log x := by dsimp [x]; exact Real.log_natCast_nonneg X
    have hlogLe : Real.log x ≤ logScale X := by dsimp [x, logScale]; linarith
    have hbd := Chebyshev.psi_sub_theta_le (x := x) (by dsimp [x]; exact_mod_cast hX)
    have hdiv := div_le_div_of_nonneg_right hbd hx.le
    change (Chebyshev.psi x - Chebyshev.theta x) / x ≤ 2 * (logScale X / r)
    calc
      _ ≤ (2 * r * Real.log x) / x := hdiv
      _ = 2 * Real.log x / r := by rw [← hrsq]; field_simp
      _ ≤ 2 * logScale X / r := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogLe (by norm_num)) hr.le
      _ = _ := by ring
  · exact hupper

/-- Prime number theorem in the Chebyshev-theta form used by the argument. -/
theorem theta_ratio :
    Tendsto (fun X : ℕ => Chebyshev.theta (X : ℝ) / (X : ℝ)) atTop (𝓝 1) := by
  have h := psi_ratio.sub psi_sub_theta_ratio
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [] with X
  ring

#print axioms psi_ratio
#print axioms psi_sub_theta_ratio
#print axioms theta_ratio
end PositiveGap.ThetaPNT
