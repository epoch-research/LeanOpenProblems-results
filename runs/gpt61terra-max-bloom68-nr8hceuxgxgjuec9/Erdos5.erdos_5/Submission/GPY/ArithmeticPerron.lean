import Submission.GPY.PerronKernel
import Submission.GPY.RoughTheta

/-!
# Arithmetic form of finite-height Perron inversion

The finite-height scalar Perron kernel is proved in `GPY.PerronKernel`.
Here an arbitrary absolutely convergent Dirichlet series is interchanged
with that finite vertical integral, with absolute integrability established
explicitly.  The resulting identity is a prerequisite for transferring
zero-free/logarithmic-derivative estimates to character sums; it is not
itself a zero-free region, a prime number theorem, or Siegel--Walfisz.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators LSeries.notation ArithmeticFunction
set_option maxHeartbeats 8000000
namespace GPY.ArithmeticPerron
open GPY.PerronKernel GPY.PrimePowersCharacters

/-- The vertical line used in finite-height Perron inversion. -/
noncomputable def verticalLine (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * Complex.I

theorem verticalLine_re (c t : ℝ) : (verticalLine c t).re = c := by simp [verticalLine]

theorem verticalLine_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : verticalLine c t ≠ 0 :=
  Complex.ne_zero_of_re_pos (by simpa [verticalLine] using hc)

theorem continuous_verticalLine (c : ℝ) : Continuous (verticalLine c) := by
  unfold verticalLine
  fun_prop

/-- An individual Dirichlet coefficient times the scalar Perron kernel. -/
noncomputable def coefficientIntegrand (f : ℕ → ℂ) (x c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term f (verticalLine c t) n * perronIntegrand x c t

/-- The scalar kernel has a uniform bound on a fixed positive vertical line. -/
theorem norm_perronIntegrand_le (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (t : ℝ) :
    ‖perronIntegrand x c t‖ ≤ x ^ c / c := by
  have hline : c ≤ ‖verticalLine c t‖ := by
    have h := Complex.abs_re_le_norm (verticalLine c t)
    simpa [verticalLine_re, abs_of_pos hc] using h
  unfold perronIntegrand
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_self, add_zero,
    zero_mul, sub_zero]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le c) hc hline

/-- Absolute value of a Dirichlet term is constant on a vertical line. -/
theorem norm_term_vertical (f : ℕ → ℂ) (c t : ℝ) (n : ℕ) :
    ‖LSeries.term f (verticalLine c t) n‖ = ‖LSeries.term f (c : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, verticalLine_re]
  simp only [Complex.ofReal_re]

/-- Each individual integrand is continuous and hence integrable on every
bounded vertical segment. -/
theorem coefficientIntegrand_continuous (f : ℕ → ℂ) (x c : ℝ)
    (hx : 0 < x) (hc : 0 < c) (n : ℕ) : Continuous (coefficientIntegrand f x c n) := by
  by_cases hn : n = 0
  · subst n
    have heq : coefficientIntegrand f x c 0 = fun _ => 0 := by
      funext t
      simp [coefficientIntegrand]
    rw [heq]
    exact continuous_const
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    letI : NeZero (n : ℂ) := ⟨hn0⟩
    have hpow : Continuous (fun t : ℝ => (n : ℂ) ^ verticalLine c t) :=
      (continuous_const_cpow (n : ℂ)).comp (continuous_verticalLine c)
    have hpow0 : ∀ t : ℝ, (n : ℂ) ^ verticalLine c t ≠ 0 := fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)
    have hterm : Continuous (fun t : ℝ => LSeries.term f (verticalLine c t) n) := by
      simp only [LSeries.term_of_ne_zero hn]
      exact continuous_const.div₀ hpow hpow0
    exact hterm.mul (continuous_perronIntegrand hx.ne' hc.ne')

theorem coefficientIntegrand_integrableOn (f : ℕ → ℂ) (x c H : ℝ)
    (hx : 0 < x) (hc : 0 < c) (n : ℕ) :
    IntegrableOn (coefficientIntegrand f x c n) (Set.Ioc (-H) H) :=
  (coefficientIntegrand_continuous f x c hx hc n).integrableOn_Ioc

/-- A summable, height-uniform majorant for the norms of the coefficient
integrands. -/
theorem norm_coefficientIntegrand_le (f : ℕ → ℂ) (x c : ℝ)
    (hx : 0 < x) (hc : 0 < c) (n : ℕ) (t : ℝ) :
    ‖coefficientIntegrand f x c n t‖ ≤
      ‖LSeries.term f (c : ℂ) n‖ * (x ^ c / c) := by
  rw [coefficientIntegrand, norm_mul, norm_term_vertical]
  exact mul_le_mul_of_nonneg_left (norm_perronIntegrand_le x c hx hc t) (norm_nonneg _)

/-- The integrals of the coefficient norms form a summable series. -/
theorem summable_integral_norm_coefficientIntegrand (f : ℕ → ℂ) (x c H : ℝ)
    (hx : 0 < x) (hc : 0 < c) (hH : 0 ≤ H) (hf : LSeriesSummable f (c : ℂ)) :
    Summable (fun n : ℕ => ∫ t : ℝ in Set.Ioc (-H) H, ‖coefficientIntegrand f x c n t‖) := by
  let B : ℝ := (2 * H) * (x ^ c / c)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmajor : Summable (fun n : ℕ => B * ‖LSeries.term f (c : ℂ) n‖) :=
    (summable_norm_iff.mpr hf).mul_left B
  apply hmajor.of_nonneg_of_le
  · intro n
    exact integral_nonneg (fun t => norm_nonneg _)
  · intro n
    have hbound := setIntegral_mono_on (coefficientIntegrand_integrableOn f x c H hx hc n).norm
      (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc
      (fun t ht => norm_coefficientIntegrand_le f x c hx hc n t)
    calc
      _ ≤ ∫ _t : ℝ in Set.Ioc (-H) H, ‖LSeries.term f (c : ℂ) n‖ * (x ^ c / c) := hbound
      _ = B * ‖LSeries.term f (c : ℂ) n‖ := by
        rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (by linarith : 0 ≤ H - -H)]
        simp only [smul_eq_mul]
        dsimp [B]
        ring

/-- The `n`th term of the Dirichlet series can be moved into the argument
of the scalar Perron kernel. -/
theorem coefficientIntegrand_eq (f : ℕ → ℂ) (x c : ℝ) (hx : 0 < x)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    coefficientIntegrand f x c n t = f n * perronIntegrand (x / (n : ℝ)) c t := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((x / (n : ℝ) : ℝ) : ℂ) ^ verticalLine c t =
      (x : ℂ) ^ verticalLine c t / (n : ℂ) ^ verticalLine c t := by
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le hnR]
    simp only [Complex.ofReal_natCast]
  unfold coefficientIntegrand perronIntegrand
  rw [LSeries.term_of_ne_zero hn]
  change f n / (n : ℂ) ^ verticalLine c t *
      ((x : ℂ) ^ verticalLine c t / verticalLine c t) =
    f n * (((x / (n : ℝ) : ℝ) : ℂ) ^ verticalLine c t / verticalLine c t)
  rw [hpow]
  ring

/-- Exact finite-height Perron integral of an arbitrary absolutely convergent
Dirichlet series, expressed as a convergent scalar-kernel series. -/
theorem arithmetic_perron_eq_tsum (f : ℕ → ℂ) (x c H : ℝ)
    (hx : 0 < x) (hc : 0 < c) (hH : 0 ≤ H) (hf : LSeriesSummable f (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ in (-H)..H, LSeries f (verticalLine c t) * perronIntegrand x c t) =
      ∑' n : ℕ, if n = 0 then 0 else f n * truncatedPerronKernel (x / (n : ℝ)) c H := by
  have hInt (n : ℕ) : IntegrableOn (coefficientIntegrand f x c n) (Set.Ioc (-H) H) :=
    coefficientIntegrand_integrableOn f x c H hx hc n
  have hsum := summable_integral_norm_coefficientIntegrand f x c H hx hc hH hf
  have hswap := integral_tsum_of_summable_integral_norm hInt hsum
  have heq (t : ℝ) : (∑' n : ℕ, coefficientIntegrand f x c n t) =
      LSeries f (verticalLine c t) * perronIntegrand x c t := by
    simp only [coefficientIntegrand, tsum_mul_right, LSeries]
  simp_rw [heq] at hswap
  rw [intervalIntegral.integral_of_le (by linarith : -H ≤ H), ← hswap, ← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [coefficientIntegrand]
  · rw [if_neg hn]
    have hi : (∫ t : ℝ in Set.Ioc (-H) H, coefficientIntegrand f x c n t) =
        f n * ∫ t : ℝ in Set.Ioc (-H) H, perronIntegrand (x / (n : ℝ)) c t := by
      rw [← MeasureTheory.integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact coefficientIntegrand_eq f x c hx n hn t
    rw [hi, truncatedPerronKernel, intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
    ring

/-- Specialization to the von Mangoldt twist of a Dirichlet character. -/
theorem character_perron_eq_tsum (q : ℕ) (χ : DirichletCharacter ℂ q) (x c H : ℝ)
    (hx : 0 < x) (hc : 1 < c) (hH : 0 ≤ H) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ in (-H)..H,
        LSeries (fun n : ℕ => χ (n : ZMod q) * (Λ n : ℂ)) (verticalLine c t) *
          perronIntegrand x c t) =
      ∑' n : ℕ, if n = 0 then 0 else
        (Λ n : ℂ) * χ (n : ZMod q) * truncatedPerronKernel (x / (n : ℝ)) c H := by
  have hf : LSeriesSummable (fun n : ℕ => χ (n : ZMod q) * (Λ n : ℂ)) (c : ℂ) := by
    change LSeriesSummable ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (Λ n : ℂ))) (c : ℂ)
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := (c : ℂ)) (by simpa using hc)
  have h := arithmetic_perron_eq_tsum (fun n : ℕ => χ (n : ZMod q) * (Λ n : ℂ))
    x c H hx (by linarith) hH hf
  convert h using 1
  apply tsum_congr
  intro n
  split_ifs <;> ring

/-- On the convergent line the character Dirichlet series is the negative
logarithmic derivative of its continued L-function. -/
theorem character_perron_eq_logderiv (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (x c H : ℝ) (hx : 0 < x) (hc : 1 < c) (hH : 0 ≤ H) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ in (-H)..H,
        (-deriv (DirichletCharacter.LFunction χ) (verticalLine c t) /
          DirichletCharacter.LFunction χ (verticalLine c t)) * perronIntegrand x c t) =
      ∑' n : ℕ, if n = 0 then 0 else
        (Λ n : ℂ) * χ (n : ZMod q) * truncatedPerronKernel (x / (n : ℝ)) c H := by
  have h := character_perron_eq_tsum q χ x c H hx hc hH
  apply Eq.trans ?_ h
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have hs : 1 < (verticalLine c t).re := by simpa [verticalLine_re] using hc
  have hseries := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    ← DirichletCharacter.LFunction_eq_LSeries χ hs] at hseries
  change (-deriv (DirichletCharacter.LFunction χ) (verticalLine c t) /
      DirichletCharacter.LFunction χ (verticalLine c t)) * perronIntegrand x c t =
    LSeries ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (Λ n : ℂ)))
      (verticalLine c t) * perronIntegrand x c t
  rw [hseries]

#print axioms character_perron_eq_logderiv
#print axioms norm_perronIntegrand_le
#print axioms coefficientIntegrand_continuous
#print axioms summable_integral_norm_coefficientIntegrand
#print axioms coefficientIntegrand_eq
#print axioms arithmetic_perron_eq_tsum
#print axioms character_perron_eq_tsum
end GPY.ArithmeticPerron
