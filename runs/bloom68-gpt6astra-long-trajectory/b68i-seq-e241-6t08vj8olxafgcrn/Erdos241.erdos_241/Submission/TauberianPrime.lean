import Submission.TauberianSmoothing
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# The unconditional Chebyshev input to Fourier Tauberian smoothing

We connect Chebyshev's bound and the continuous von Mangoldt L-series remainder
to the one-sided Laplace transform of `exp (-t) * psi (exp t) - 1`.
This file imports no problem-specific specification and assumes no prime-number
theorem or prime-power density statement.
-/

noncomputable section

open Filter MeasureTheory Set Complex Asymptotics
open scoped Topology FourierTransform

namespace Tauberian

/-- Chebyshev's function in logarithmic coordinates, normalized by its expected size. -/
def normalizedPsi (t : ℝ) : ℝ := Real.exp (-t) * Chebyshev.psi (Real.exp t)

lemma normalizedPsi_nonneg (t : ℝ) : 0 ≤ normalizedPsi t :=
  mul_nonneg (Real.exp_pos _).le (Chebyshev.psi_nonneg _)

lemma normalizedPsi_le (t : ℝ) : normalizedPsi t ≤ Real.log 4 + 4 := by
  have h := mul_le_mul_of_nonneg_left
    (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le) (Real.exp_pos (-t)).le
  calc
    normalizedPsi t ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) := h
    _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
    _ = Real.log 4 + 4 := by rw [← Real.exp_add]; simp

lemma measurable_normalizedPsi : Measurable normalizedPsi :=
  (Real.measurable_exp.comp measurable_neg).mul
    (Chebyshev.psi_mono.measurable.comp Real.measurable_exp)

/-- The bounded remainder whose half-line Laplace transform has a continuous boundary. -/
def psiRemainder (t : ℝ) : ℂ := (normalizedPsi t : ℂ) - 1

lemma measurable_psiRemainder : Measurable psiRemainder :=
  (Complex.measurable_ofReal.comp measurable_normalizedPsi).sub measurable_const

lemma norm_psiRemainder_le (t : ℝ) : ‖psiRemainder t‖ ≤ Real.log 4 + 5 := by
  calc
    ‖psiRemainder t‖ ≤ ‖(normalizedPsi t : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = normalizedPsi t + 1 := by simp [Real.norm_of_nonneg (normalizedPsi_nonneg t)]
    _ ≤ Real.log 4 + 5 := by linarith [normalizedPsi_le t]

lemma sum_vonMangoldt_eq_psi (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi x := by
  simp [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc]

lemma sum_vonMangoldt_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  apply IsBigO.of_bound (Real.log 4 + 4)
  filter_upwards with n
  have hs : (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (n : ℝ) := by simpa using sum_vonMangoldt_eq_psi (n : ℝ)
  rw [hs, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

/-- The substitution `x = exp t` in the integral representation of the von Mangoldt series. -/
lemma psi_exp_integrand (s : ℂ) (t : ℝ) :
    Real.exp t • ((Chebyshev.psi (Real.exp t) : ℂ) *
      (Real.exp t : ℂ) ^ (-(s + 1))) =
      Complex.exp (-s * t) * Chebyshev.psi (Real.exp t) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_ne_zero t)),
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  change (Real.exp t : ℂ) * _ = _
  rw [Complex.ofReal_exp]
  calc
    _ = (Complex.exp (t : ℂ) * Complex.exp ((t : ℂ) * (-(s + 1)))) *
        Chebyshev.psi (Real.exp t) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; ring

/-- An unconditional Laplace/Dirichlet-series identity, in the normalization needed
by the bounded Tauberian argument. -/
lemma laplace_normalizedPsi {z : ℂ} (hz : 0 < z.re) :
    laplace (fun t ↦ (normalizedPsi t : ℂ)) z =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) / (z + 1) := by
  have hs : 1 < (z + 1).re := by simpa using hz
  have h := LSeries_eq_mul_integral_of_nonneg ArithmeticFunction.vonMangoldt
    (r := 1) zero_le_one hs sum_vonMangoldt_isBigO
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hsum (x : ℝ) :
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) =
        (Chebyshev.psi x : ℂ) := by
    rw [← Complex.ofReal_sum, sum_vonMangoldt_eq_psi]
  simp_rw [hsum] at h
  have hsub := integral_comp_exp_Ioi
    (fun y : ℝ ↦ (Chebyshev.psi y : ℂ) * (y : ℂ) ^ (-((z + 1) + 1))) 0
  simp only [Real.exp_zero, psi_exp_integrand] at hsub
  have heq : laplace (fun t ↦ (normalizedPsi t : ℂ)) z =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(z + 1) * t) * Chebyshev.psi (Real.exp t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [normalizedPsi, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [heq, hsub]
  rw [h, mul_div_cancel_left₀ _ (ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith))]

lemma vonMangoldt_residueClass_one (n : ℕ) :
    ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 1) n =
      ArithmeticFunction.vonMangoldt n := by
  apply Set.indicator_of_mem
  exact Subsingleton.elim _ _

/-- The pole-subtracted von Mangoldt L-series supplied by Mathlib. -/
def vonMangoldtBoundary (s : ℂ) : ℂ :=
  ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) s

lemma continuousOn_vonMangoldtBoundary :
    ContinuousOn vonMangoldtBoundary {s | 1 ≤ s.re} :=
  ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux _

lemma vonMangoldtBoundary_eq {s : ℂ} (hs : 1 < s.re) :
    vonMangoldtBoundary s =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s - 1 / (s - 1) := by
  simpa only [vonMangoldtBoundary, vonMangoldt_residueClass_one, Nat.totient_one,
    Nat.cast_one, inv_one] using
    ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux
      (a := (1 : ZMod 1)) isUnit_one hs

/-- The continuous boundary remainder after changing from the Dirichlet-series
normalization to the Laplace transform of `psiRemainder`. -/
def psiBoundary (z : ℂ) : ℂ := (vonMangoldtBoundary (z + 1) - 1) / (z + 1)

lemma continuousOn_psiBoundary : ContinuousOn psiBoundary {z | 0 ≤ z.re} := by
  apply ContinuousOn.div
  · apply ContinuousOn.sub _ continuousOn_const
    apply continuousOn_vonMangoldtBoundary.comp (by fun_prop)
    intro z hz
    simp only [mem_ofPred_eq, add_re, one_re] at *
    linarith
  · fun_prop
  · intro z hz
    apply ne_zero_of_re_pos
    simp only [mem_ofPred_eq, add_re, one_re] at *
    linarith

/-- All hypotheses of the Fourier boundary theorem are discharged for Chebyshev's
remainder; no Tauberian or prime-number asymptotic is used in this identity. -/
lemma laplace_psiRemainder {z : ℂ} (hz : 0 < z.re) :
    laplace psiRemainder z = psiBoundary z := by
  have ha : AEStronglyMeasurable (fun t ↦ (normalizedPsi t : ℂ)) :=
    (Complex.measurable_ofReal.comp measurable_normalizedPsi).aestronglyMeasurable
  have habound : ∀ t, ‖(normalizedPsi t : ℂ)‖ ≤ Real.log 4 + 4 := by
    intro t
    simpa [Real.norm_of_nonneg (normalizedPsi_nonneg t)] using normalizedPsi_le t
  have he := integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  have hsplit : laplace psiRemainder z =
      laplace (fun t ↦ (normalizedPsi t : ℂ)) z -
        ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) := by
    simp only [laplace, psiRemainder, mul_sub, mul_one]
    exact integral_sub (integrable_laplace ha habound hz) he
  rw [hsplit, laplace_normalizedPsi hz,
    integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg]
  rw [psiBoundary, vonMangoldtBoundary_eq (by simpa using hz)]
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hz1 : z + 1 ≠ 0 := ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith)
  simp only [add_sub_cancel_right]
  field_simp [hz0, hz1]
  ring

/-- **Unconditional band-limited Tauberian smoothing for Chebyshev's function.**
The only premises concern the test function, not primes or the zeta function. -/
theorem tendsto_psiRemainder_smoothing {φ : ℝ → ℂ}
    (hφ : Integrable φ) (hc : HasCompactSupport φ) (hφF : Integrable (𝓕 φ)) :
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), psiRemainder t * 𝓕 φ (t - x))
      atTop (𝓝 0) :=
  tendsto_smoothing_zero measurable_psiRemainder.aestronglyMeasurable norm_psiRemainder_le
    continuousOn_psiBoundary (fun _ hz ↦ laplace_psiRemainder hz) hφ hc hφF

end Tauberian
