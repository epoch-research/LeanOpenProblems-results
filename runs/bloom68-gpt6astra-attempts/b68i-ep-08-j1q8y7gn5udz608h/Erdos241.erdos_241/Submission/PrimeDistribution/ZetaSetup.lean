import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# The analytic input to Newman's prime-distribution argument

For `newmanG t = exp (-t) * ψ (exp t) - 1`, we prove boundedness, local
integrability, and the Laplace-transform identity

`∫₀^∞ exp (-s*t) * newmanG t dt = -ζ'(1+s)/(ζ(1+s)*(1+s)) - 1/s`.

Multiplying the pole of zeta away gives an explicit analytic continuation to
an open set containing the closed right half-plane. All facts about zeta and
Chebyshev functions used here are proved in mathlib.
-/

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Erdos241.PrimeDistribution

noncomputable def zetaRegular : ℂ → ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 1

lemma differentiable_zetaRegular : Differentiable ℂ zetaRegular :=
  DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

lemma zetaRegular_eq {s : ℂ} (hs : s ≠ 1) :
    zetaRegular s = (s - 1) * riemannZeta s := by
  simp [zetaRegular, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]

lemma zetaRegular_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : zetaRegular s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [zetaRegular_eq hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs)

lemma deriv_zetaRegular_eq {s : ℂ} (hs : s ≠ 1) :
    deriv zetaRegular s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
  simpa [zetaRegular, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq] using
    DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs

/-- A globally defined representative of the continued Laplace transform. -/
noncomputable def laplaceRemainder (s : ℂ) : ℂ :=
  (-deriv zetaRegular (1 + s) / zetaRegular (1 + s) - 1) / (1 + s)

def continuationDomain : Set ℂ :=
  {s | zetaRegular (1 + s) ≠ 0 ∧ 1 + s ≠ 0}

lemma isOpen_continuationDomain : IsOpen continuationDomain := by
  exact (isOpen_ne_fun (differentiable_zetaRegular.continuous.comp
    (continuous_const.add continuous_id)) continuous_const).inter
    (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const)

lemma rightHalfPlane_subset_continuationDomain :
    {s : ℂ | 0 ≤ s.re} ⊆ continuationDomain := by
  intro s hs
  change 0 ≤ s.re at hs
  refine ⟨zetaRegular_ne_zero ?_, Complex.ne_zero_of_re_pos ?_⟩ <;>
    simp only [Complex.add_re, Complex.one_re] <;> linarith

lemma analyticOnNhd_laplaceRemainder :
    AnalyticOnNhd ℂ laplaceRemainder continuationDomain := by
  intro s hs
  have ha : AnalyticAt ℂ (fun z : ℂ => 1 + z) s :=
    analyticAt_const.add analyticAt_id
  exact (((differentiable_zetaRegular.deriv.analyticAt (1 + s)).comp ha).neg.div
    ((differentiable_zetaRegular.analyticAt (1 + s)).comp ha) hs.1).sub
      analyticAt_const |>.div ha hs.2

lemma laplaceRemainder_eq {s : ℂ} (hs : 0 < s.re) :
    laplaceRemainder s =
      -deriv riemannZeta (1 + s) / riemannZeta (1 + s) / (1 + s) - 1 / s := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hs1 : 1 + s ≠ 1 := by simpa using hs0
  have hz : riemannZeta (1 + s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have hs2 : 1 + s ≠ 0 := Complex.ne_zero_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]; linarith)
  rw [laplaceRemainder, deriv_zetaRegular_eq hs1, zetaRegular_eq hs1]
  simp only [add_sub_cancel_left]
  field_simp
  ring

/-- The real bounded function to which Newman's theorem would apply. -/
noncomputable def newmanG (t : ℝ) : ℝ :=
  Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1

lemma measurable_newmanG : Measurable newmanG := by
  exact (Real.measurable_exp.comp measurable_neg |>.mul
    (Chebyshev.psi_mono.measurable.comp Real.measurable_exp)).sub measurable_const

lemma norm_newmanG_le (t : ℝ) : ‖newmanG t‖ ≤ Real.log 4 + 5 := by
  have hp := Chebyshev.psi_nonneg (Real.exp t)
  have hu := Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
  have he := Real.exp_pos t
  have hb : Real.exp (-t) * Chebyshev.psi (Real.exp t) ≤ Real.log 4 + 4 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ he]
    exact hu
  have hn : 0 ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) := by positivity
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [newmanG, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma locallyIntegrable_newmanG : LocallyIntegrable newmanG volume := by
  refine (continuous_const.locallyIntegrable (f := fun _ : ℝ => Real.log 4 + 5)).mono
    measurable_newmanG.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t =>
    (norm_newmanG_le t).trans (le_abs_self _)

lemma integrableOn_newmanLaplace {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * (newmanG t : ℂ)) (Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => Real.exp (-s.re * t) * (Real.log 4 + 5))
      (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).mul_const _
  apply hb.mono'
  · exact (((Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal)).measurable).mul
      (Complex.continuous_ofReal.measurable.comp measurable_newmanG)).aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_newmanG_le t) (Real.exp_pos _).le

lemma psi_eq_sum_Icc_one (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
  have hi : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [Chebyshev.psi, hi]

lemma vonMangoldt_sum_isBigO :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k)
      =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (Real.log 4 + 4)
  filter_upwards with n
  have heq : (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi n := by simp [psi_eq_sum_Icc_one]
  rw [heq, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

private lemma exp_change_integrand (s : ℂ) (t : ℝ) :
    Real.exp t • ((Chebyshev.psi (Real.exp t) : ℂ) *
      (Real.exp t : ℂ) ^ (-(1 + s + 1))) =
    Complex.exp (-s * t) * (Real.exp (-t) * Chebyshev.psi (Real.exp t) : ℝ) := by
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne')]
  rw [← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  push_cast
  calc
    _ = (Complex.exp (t : ℂ) * Complex.exp ((t : ℂ) * -(1 + s + 1))) *
        Chebyshev.psi (Real.exp t) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
      congr 2
      ring

lemma laplace_newmanG_eq {s : ℂ} (hs : 0 < s.re) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * (newmanG t : ℂ)) =
      laplaceRemainder s := by
  have hs1 : 1 < (1 + s).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hs2 : 1 + s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hL := LSeries_eq_mul_integral_of_nonneg ArithmeticFunction.vonMangoldt
    (by norm_num : (0 : ℝ) ≤ 1) hs1 vonMangoldt_sum_isBigO
    (fun n => ArithmeticFunction.vonMangoldt_nonneg (n := n))
  have hsum (t : ℝ) :
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) =
        (Chebyshev.psi t : ℂ) := by
    rw [psi_eq_sum_Icc_one]
    push_cast
    rfl
  simp_rw [hsum] at hL
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1] at hL
  have hchange := integral_comp_exp_Ioi
    (fun t : ℝ => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(1 + s + 1))) 0
  simp only [Real.exp_zero] at hchange
  simp_rw [exp_change_integrand] at hchange
  rw [← hchange] at hL
  have hmain :
      (∫ t : ℝ in Ioi 0,
        Complex.exp (-s * t) * (Real.exp (-t) * Chebyshev.psi (Real.exp t) : ℝ)) =
        -deriv riemannZeta (1 + s) / riemannZeta (1 + s) / (1 + s) := by
    exact (eq_div_iff hs2).mpr (by simpa only [mul_comm] using hL.symm)
  have he : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hs) 0
  have hi : IntegrableOn (fun t : ℝ =>
      Complex.exp (-s * t) * (Real.exp (-t) * Chebyshev.psi (Real.exp t) : ℝ)) (Ioi 0) := by
    apply ((integrableOn_newmanLaplace hs).add he).congr
    filter_upwards with t
    simp [newmanG, mul_sub]
  calc
    _ = (∫ t : ℝ in Ioi 0,
        Complex.exp (-s * t) * (Real.exp (-t) * Chebyshev.psi (Real.exp t) : ℝ)) -
        ∫ t : ℝ in Ioi 0, Complex.exp (-s * t) := by
      rw [← integral_sub hi he]
      congr 1
      ext t
      simp [newmanG, mul_sub]
    _ = _ := by
      rw [hmain, integral_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hs),
        laplaceRemainder_eq hs]
      simp

end Erdos241.PrimeDistribution
