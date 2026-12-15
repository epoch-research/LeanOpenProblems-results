import Submission.GPY.GrowingMagnitude
import Submission.GPY.UniformRawEuler

/-!
# Uniform raw Euler limits on a polynomially growing frequency box

Unlike fixed compact-box convergence, this result permits the scaled
frequency radius to grow as a fixed positive power of `L`.  It uses the
quantitative product-variation and pole-removal estimates and still does not
by itself control the complementary frequency tail.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.GrowingBox
open GPY.EulerAbsolute GPY.EulerLimit GPY.ScaledEulerPointwise GPY.ScaledZetaUniform
open GPY.GrowingZeta GPY.GrowingEuler GPY.GrowingRadius GPY.GrowingMagnitude
open GPY.UniformScaledEuler GPY.UniformRawEuler GPY.RootDensity GPY.SingularConvergence

/-- Algebraic error bound for a normalized Euler product times the scaled
zeta ratio.  The two logarithmic exponents are combined without assuming
any nonvanishing of the Euler product. -/
theorem factorized_error_le
    (k m q : ℕ) (B L M V D : ℝ) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (P σ Z Q : ℂ)
    (hP : ‖P‖ ≤ M * (1 + Real.log L) ^ m)
    (hvar : ‖P - σ‖ ≤ V * (B + 1) * ((1 + Real.log L) ^ q / L))
    (hzeta : ‖Z - Q‖ ≤ (1 + B ^ 2) ^ k * D * (B / L))
    (hmodel : ‖Q‖ ≤ (1 + B ^ 2) ^ k) :
    ‖P * Z - σ * Q‖ ≤
      (M * D + V) * (1 + Real.log L) ^ (m + q) *
        ((1 + B ^ 2) ^ k * (B + 1)) / L := by
  let F : ℝ := 1 + Real.log L
  let U : ℝ := (1 + B ^ 2) ^ k
  have hL0 : 0 < L := by linarith
  have hF : 1 ≤ F := by dsimp [F]; linarith [Real.log_nonneg hL]
  have hF0 : 0 ≤ F := by linarith
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hFm : F ^ m ≤ F ^ (m + q) := pow_le_pow_right₀ hF (by omega)
  have hFq : F ^ q ≤ F ^ (m + q) := pow_le_pow_right₀ hF (by omega)
  have hP' : ‖P‖ ≤ M * F ^ (m + q) := hP.trans (mul_le_mul_of_nonneg_left hFm hM)
  have hvar' : ‖P - σ‖ ≤ V * (B + 1) * (F ^ (m + q) / L) := by
    apply hvar.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ V * (B + 1))
    exact div_le_div_of_nonneg_right hFq hL0.le
  have hzeta' : ‖Z - Q‖ ≤ U * D * ((B + 1) / L) := by
    apply hzeta.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hU hD)
    apply div_le_div_of_nonneg_right _ hL0.le
    linarith
  have hfirst : ‖P‖ * ‖Z - Q‖ ≤
      (M * F ^ (m + q)) * (U * D * ((B + 1) / L)) :=
    mul_le_mul hP' hzeta' (norm_nonneg _) (by positivity)
  have hsecond : ‖P - σ‖ * ‖Q‖ ≤
      (V * (B + 1) * (F ^ (m + q) / L)) * U :=
    mul_le_mul hvar' hmodel (norm_nonneg _) (by positivity)
  exact (norm_mul_sub_mul_le P σ Z Q).trans ((add_le_add hfirst hsecond).trans (by
    dsimp [F, U]
    ring_nf
    exact le_rfl))

/-- For the chosen growing radius, the preceding error majorant tends to
zero for every fixed exponent and constants. -/
theorem eventually_growing_error_small (k q : ℕ) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      C * (1 + Real.log L) ^ q *
        ((1 + radiusBound k L ^ 2) ^ k * (radiusBound k L + 1)) / L ≤ ε := by
  let D : ℝ := C * (5 * (17 : ℝ) ^ k)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlim : Tendsto (fun L : ℝ => D * ((1 + Real.log L) ^ q / Real.sqrt L))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_log_one_add_pow_div_sqrt q).const_mul D
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const hε] with L hL hsmall
  have hL0 : 0 < L := by linarith
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hF : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL]
  have hfactor := radius_model_factor_le k hL
  have hmul := mul_le_mul_of_nonneg_left hfactor (show 0 ≤ C * (1 + Real.log L) ^ q by positivity)
  have hdiv := div_le_div_of_nonneg_right hmul hL0.le
  have hsfrac : Real.sqrt L / L = 1 / Real.sqrt L := by
    field_simp
    nlinarith [Real.sq_sqrt hL0.le]
  have heq : C * (1 + Real.log L) ^ q * ((5 * (17 : ℝ) ^ k) * Real.sqrt L) / L =
      D * ((1 + Real.log L) ^ q / Real.sqrt L) := by
    dsimp [D]
    calc
      _ = (C * (5 * (17 : ℝ) ^ k)) * (1 + Real.log L) ^ q * (Real.sqrt L / L) := by ring
      _ = _ := by rw [hsfrac]; ring
  exact ⟨hL, hdiv.trans (heq.le.trans hsmall.le)⟩

/-- The actual scaled mass Euler products converge uniformly to their pole
models on boxes of radius `L^(1/(4(k+1)))`, simultaneously for all tuples
in logarithmic windows. -/
theorem mass_raw_uniform_on_growing_box (k : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ∀ t u : ℝ, |t| ≤ radius k L → |u| ≤ radius k L →
        ‖(L : ℂ) ^ k * rawProduct (massDensity S) (1 / L) (t / L) (u / L) -
          (singularSeries S : ℂ) *
            ((line 1 t * line 1 u) / (line 1 t + line 1 u)) ^ k‖ ≤ ε := by
  obtain ⟨D, r, hD, hr, hzeta⟩ := scaled_zeta_ratio_quantitative k
  obtain ⟨M, hM, m, hmag⟩ := mass_product_norm_log k A hA
  obtain ⟨V, hV, q, hvar⟩ := mass_product_variation_log k A hA
  let C : ℝ := M * D + V
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [eventually_radius_zeta_range k D r hD hr,
    eventually_growing_error_small k (m + q) C ε hC hε] with L ⟨hL, hrad, hhalf⟩ ⟨_, hsmall⟩
    H S hH hk hs t u ht hu
  have hL0 : 0 < L := by linarith
  let B := radiusBound k L
  have hB : 0 ≤ B := by have hR := radius_ge_one k hL; dsimp [B, radiusBound]; linarith
  have hnorm : ‖line 1 t‖ + ‖line 1 u‖ ≤ B := by
    have h1 := norm_unit_line_le t
    have h2 := norm_unit_line_le u
    dsimp [B, radiusBound]
    linarith
  have hst : ‖scaled (line 1 t) L‖ + ‖scaled (line 1 u) L‖ ≤ B / L := by
    rw [norm_scaled _ hL0, norm_scaled _ hL0, ← add_div]
    exact div_le_div_of_nonneg_right hnorm hL0.le
  have hs0 : 0 ≤ (scaled (line 1 t) L).re := (scaled_re_pos (by simp) hL0).le
  have ht0 : 0 ≤ (scaled (line 1 u) L).re := (scaled_re_pos (by simp) hL0).le
  let P : ℂ := ∏' p : ℕ, GPY.MassEulerAnalytic.factor S p
    (scaled (line 1 t) L, scaled (line 1 u) L)
  let Z : ℂ := scaledZetaRatio k (line 1 t) (line 1 u) L
  let Q : ℂ := ((line 1 t * line 1 u) / (line 1 t + line 1 u)) ^ k
  have hp := hmag L hL H S hH hk hs _ _ hs0 ht0
  have hv := hvar B L hB hL H S hH hk hs _ _ hs0 ht0 hst
  have hz := hzeta B L hB hL0 hrad hhalf k (le_refl k) (line 1 t) (line 1 u)
    (by simp) (by simp) hnorm
  have hQ := norm_pole_kernel_pow_le k k (le_refl k) B hB (line 1 t) (line 1 u)
    (by simp) (by simp) hnorm
  have herr := factorized_error_le k m q B L M V D hB hL hM.le hV.le hD.le
    P (singularSeries S : ℂ) Z Q hp hv hz hQ
  have heq := scaled_mass_raw_eq S t u L hL0
  rw [hk] at heq
  rw [← heq] at herr
  exact herr.trans hsmall

/-- The analogous growing-box limit for prime-conditioned products and
every distinguished shift, with its exact effective degree. -/
theorem prime_raw_uniform_on_growing_box (k : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ∀ t u : ℝ, |t| ≤ radius k L → |u| ≤ radius k L →
        ‖(L : ℂ) ^ GPY.PrimeEulerAnalytic.degree S h *
            rawProduct (primeDensity S h) (1 / L) (t / L) (u / L) -
          (singularSeries (insert h S) : ℂ) *
            ((line 1 t * line 1 u) / (line 1 t + line 1 u)) ^
              GPY.PrimeEulerAnalytic.degree S h‖ ≤ ε := by
  obtain ⟨D, r, hD, hr, hzeta⟩ := scaled_zeta_ratio_quantitative k
  obtain ⟨M, hM, m, hmag⟩ := prime_product_norm_log k A hA
  obtain ⟨V, hV, q, hvar⟩ := prime_product_variation_log k A hA
  let C : ℝ := M * D + V
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [eventually_radius_zeta_range k D r hD hr,
    eventually_growing_error_small k (m + q) C ε hC hε] with L ⟨hL, hrad, hhalf⟩ ⟨_, hsmall⟩
    H S h hH hk hs hh t u ht hu
  have hL0 : 0 < L := by linarith
  let B := radiusBound k L
  have hB : 0 ≤ B := by have hR := radius_ge_one k hL; dsimp [B, radiusBound]; linarith
  have hnorm : ‖line 1 t‖ + ‖line 1 u‖ ≤ B := by
    have h1 := norm_unit_line_le t
    have h2 := norm_unit_line_le u
    dsimp [B, radiusBound]
    linarith
  have hst : ‖scaled (line 1 t) L‖ + ‖scaled (line 1 u) L‖ ≤ B / L := by
    rw [norm_scaled _ hL0, norm_scaled _ hL0, ← add_div]
    exact div_le_div_of_nonneg_right hnorm hL0.le
  have hs0 : 0 ≤ (scaled (line 1 t) L).re := (scaled_re_pos (by simp) hL0).le
  have ht0 : 0 ≤ (scaled (line 1 u) L).re := (scaled_re_pos (by simp) hL0).le
  let d := GPY.PrimeEulerAnalytic.degree S h
  have hd : d ≤ k := by simpa only [d, hk] using GPY.UniformEulerFactors.prime_degree_le_card S h
  let P : ℂ := ∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p
    (scaled (line 1 t) L, scaled (line 1 u) L)
  let Z : ℂ := scaledZetaRatio d (line 1 t) (line 1 u) L
  let Q : ℂ := ((line 1 t * line 1 u) / (line 1 t + line 1 u)) ^ d
  have hp := hmag L hL H S h hH hk hs hh _ _ hs0 ht0
  have hv := hvar B L hB hL H S h hH hk hs hh _ _ hs0 ht0 hst
  have hz := hzeta B L hB hL0 hrad hhalf d hd (line 1 t) (line 1 u)
    (by simp) (by simp) hnorm
  have hQ := norm_pole_kernel_pow_le k d hd B hB (line 1 t) (line 1 u)
    (by simp) (by simp) hnorm
  have herr := factorized_error_le k m q B L M V D hB hL hM.le hV.le hD.le
    P (singularSeries (insert h S) : ℂ) Z Q hp hv hz hQ
  rw [← scaled_prime_raw_eq S h t u L hL0] at herr
  exact herr.trans hsmall

#print axioms factorized_error_le
#print axioms eventually_growing_error_small
#print axioms mass_raw_uniform_on_growing_box
#print axioms prime_raw_uniform_on_growing_box
end GPY.GrowingBox
