import Submission.GPY.MellinTails
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Quantitative tails of the fixed GPY vertical kernel

The positive-degree unit-line kernel has an explicit polynomial tail:
its norm integrates to at most `2 exp(1) / K^m` outside `[-K,K]`.
This is an elementary analytic bound and involves neither zeta zero-free
regions nor prime-distribution estimates.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3000000
namespace GPY.VerticalTail
open GPY.EulerAbsolute GPY.VerticalKernel GPY.ScaledMellinIntegral GPY.ScaledIntegrability

/-- Exact norm of the fixed vertical kernel. -/
theorem norm_unitKernel (m : ℕ) (t : ℝ) :
    ‖unitKernel m t‖ = Real.exp 1 * (‖line 1 t‖⁻¹) ^ (m + 1) := by
  have h := norm_kernel m 1 (Real.exp (-1)) t (Real.exp_pos _)
  have he : Real.exp (-1) ^ (-(1 : ℝ)) = Real.exp 1 := by
    rw [Real.rpow_neg_one, Real.exp_neg, inv_inv]
  simpa only [unitKernel, he, norm_pow, norm_inv, line] using h

/-- Its norm is even as a function of the imaginary coordinate. -/
theorem norm_unitKernel_neg (m : ℕ) (t : ℝ) :
    ‖unitKernel m (-t)‖ = ‖unitKernel m t‖ := by
  rw [norm_unitKernel, norm_unitKernel]
  have heq : ‖line 1 (-t)‖ = ‖line 1 t‖ := by
    simp only [line, Complex.norm_add_mul_I, neg_sq]
  rw [heq]

/-- On a positive half-line the vertical kernel is bounded by the
corresponding reciprocal power. -/
theorem norm_unitKernel_le_rpow (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖unitKernel m t‖ ≤ Real.exp 1 * t ^ (-((m + 1 : ℕ) : ℝ)) := by
  have hline : t ≤ ‖line 1 t‖ := by
    have h := Complex.abs_im_le_norm (line 1 t)
    simpa only [line, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
      zero_add, abs_of_pos ht] using h
  have hinv : ‖line 1 t‖⁻¹ ≤ t⁻¹ := inv_anti₀ ht hline
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg (line 1 t))) hinv (m + 1)
  rw [norm_unitKernel]
  calc
    _ ≤ Real.exp 1 * (t⁻¹) ^ (m + 1) := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = _ := by rw [Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]

/-- The integral on one positive frequency tail has the expected
`K^(-m)` decay. -/
theorem positive_tail_le (m : ℕ) (hm : 0 < m) (K : ℝ) (hK : 0 < K) :
    (∫ t : ℝ in Ioi K, ‖unitKernel m t‖) ≤ Real.exp 1 / K ^ m := by
  let a : ℝ := -((m + 1 : ℕ) : ℝ)
  have ha : a < -1 := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [a]
    push_cast
    linarith
  have hpower : IntegrableOn (fun t : ℝ => t ^ a) (Ioi K) := integrableOn_Ioi_rpow_of_lt ha hK
  have hkernel : IntegrableOn (fun t : ℝ => ‖unitKernel m t‖) (Ioi K) :=
    (unitKernel_integrable m hm).norm.integrableOn
  have hbound : (∫ t : ℝ in Ioi K, ‖unitKernel m t‖) ≤
      ∫ t : ℝ in Ioi K, Real.exp 1 * t ^ a := by
    apply setIntegral_mono_ae_restrict hkernel (hpower.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_unitKernel_le_rpow m (lt_trans hK ht)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by linarith
  have hKpow : 0 < K ^ m := pow_pos hK _
  have hint : (∫ t : ℝ in Ioi K, Real.exp 1 * t ^ a) =
      Real.exp 1 * ((K ^ m)⁻¹ / (m : ℝ)) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt ha hK]
    have ha1 : a + 1 = -(m : ℝ) := by dsimp [a]; push_cast; ring
    rw [ha1, Real.rpow_neg hK.le, Real.rpow_natCast]
    ring
  calc
    _ ≤ ∫ t : ℝ in Ioi K, Real.exp 1 * t ^ a := hbound
    _ = Real.exp 1 * ((K ^ m)⁻¹ / (m : ℝ)) := hint
    _ ≤ Real.exp 1 * (K ^ m)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact div_le_self (inv_nonneg.mpr hKpow.le) hmR
    _ = Real.exp 1 / K ^ m := by ring

/-- The combined positive and negative vertical tails decay like `K^-m`. -/
theorem symmetric_tail_le (m : ℕ) (hm : 0 < m) (K : ℝ) (hK : 0 < K) :
    (∫ t : ℝ in (Icc (-K) K)ᶜ, ‖unitKernel m t‖) ≤ 2 * Real.exp 1 / K ^ m := by
  let f : ℝ → ℝ := fun t => ‖unitKernel m t‖
  have hfi : Integrable f := (unitKernel_integrable m hm).norm
  have hset : (Icc (-K) K)ᶜ = Iio (-K) ∪ Ioi K := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
  have hdisj : Disjoint (Iio (-K)) (Ioi K) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    simp only [Set.mem_Iio] at ht
    simp only [Set.mem_Ioi] at ht'
    linarith
  have hneg : (∫ t : ℝ in Iio (-K), f t) = ∫ t : ℝ in Ioi K, f t := by
    have hchange := integral_comp_neg_Ioi K f
    have heven : (fun t : ℝ => f (-t)) = f := by
      funext t
      exact norm_unitKernel_neg m t
    rw [heven, integral_Iic_eq_integral_Iio] at hchange
    exact hchange.symm
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hfi.integrableOn hfi.integrableOn, hneg]
  have hp := positive_tail_le m hm K hK
  dsimp [f]
  have heq : 2 * Real.exp 1 / K ^ m = 2 * (Real.exp 1 / K ^ m) := by ring
  rw [heq]
  linarith

#print axioms norm_unitKernel
#print axioms norm_unitKernel_neg
#print axioms norm_unitKernel_le_rpow
#print axioms positive_tail_le
#print axioms symmetric_tail_le
end GPY.VerticalTail
