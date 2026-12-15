import Submission.GPY.ComplexLaplace
import Submission.GPY.ScaledEulerPointwise
import Submission.GPY.VerticalKernel

/-!
# A Fubini bridge for the model GPY Mellin kernel

The inverse power of the sum of two vertical variables has an absolutely
convergent Laplace representation.  This file justifies the associated
three-variable Fubini interchange.  It concerns the model main-term kernel;
it does not estimate the actual Euler-product error.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 5000000
namespace GPY.MellinLaplace
open GPY.EulerAbsolute GPY.VerticalKernel GPY.ComplexLaplace GPY.MellinLog

/-- The logarithmic vertical kernel shifts by a complex exponential. -/
theorem kernel_exp_shift (m : ℕ) (c L t x : ℝ) :
    kernel m c (Real.exp (x - L)) t =
      kernel m c (Real.exp (-L)) t * Complex.exp (-line c t * (x : ℂ)) := by
  unfold kernel line
  have h1 : ((Real.exp (x - L) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have h2 : ((Real.exp (-L) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2]
  rw [← Complex.ofReal_log (Real.exp_pos _).le, ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp, Real.log_exp]
  have he : (((-L : ℝ) : ℂ) * (-((c : ℂ) + (t : ℂ) * Complex.I))) +
      (-((c : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ)) =
      (((x - L : ℝ) : ℂ) * (-((c : ℂ) + (t : ℂ) * Complex.I))) := by
    push_cast
    ring
  rw [← he, Complex.exp_add]
  ring

/-- A vertical kernel integral is a truncated polynomial in its logarithmic
scale. -/
theorem vertical_exp_integral (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 < c) (L x : ℝ) :
    (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, kernel m c (Real.exp (x - L)) t) =
      if x ≤ L then (((L - x) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) else 0 := by
  rw [← mellinInv_eq_integral, mellinInv_inv_pow_eq m hm c hc (Real.exp_pos _)]
  have hexp : Real.exp (x - L) ≤ 1 ↔ x ≤ L := by
    rw [Real.exp_le_one_iff, sub_nonpos]
  by_cases h : x ≤ L <;> simp [hexp, h, Real.log_exp, neg_sub]

/-- Three-variable integrand obtained after introducing the Laplace kernel. -/
noncomputable def tripleKernel (n u v : ℕ) (c L : ℝ) (z : (ℝ × ℝ) × ℝ) : ℂ :=
  laplaceKernel n (line c z.1.1 + line c z.1.2) z.2 *
    kernel u c (Real.exp (-L)) z.1.1 * kernel v c (Real.exp (-L)) z.1.2

/-- Its norm is controlled by a product of three one-dimensional integrable
kernels, uniformly in both imaginary frequencies. -/
theorem norm_tripleKernel (n u v : ℕ) (c L : ℝ) (z : (ℝ × ℝ) × ℝ) :
    ‖tripleKernel n u v c L z‖ =
      (‖kernel u c (Real.exp (-L)) z.1.1‖ * ‖kernel v c (Real.exp (-L)) z.1.2‖) *
        ‖laplaceKernel n ((2 * c : ℝ) : ℂ) z.2‖ := by
  unfold tripleKernel laplaceKernel
  simp only [norm_mul, norm_pow, Complex.norm_exp]
  have hre : (-(line c z.1.1 + line c z.1.2) * (z.2 : ℂ)).re =
      (-((2 * c : ℝ) : ℂ) * (z.2 : ℂ)).re := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, line_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hre]
  ring

theorem tripleKernel_continuous (n u v : ℕ) (c L : ℝ) (hc : 0 < c) :
    Continuous (tripleKernel n u v c L) := by
  have h1 : Continuous (fun z : (ℝ × ℝ) × ℝ => kernel u c (Real.exp (-L)) z.1.1) :=
    (kernel_continuous u c _ hc (Real.exp_pos _)).comp (continuous_fst.comp continuous_fst)
  have h2 : Continuous (fun z : (ℝ × ℝ) × ℝ => kernel v c (Real.exp (-L)) z.1.2) :=
    (kernel_continuous v c _ hc (Real.exp_pos _)).comp (continuous_snd.comp continuous_fst)
  have hl : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      laplaceKernel n (line c z.1.1 + line c z.1.2) z.2) := by
    unfold laplaceKernel line
    fun_prop
  exact (hl.mul h1).mul h2

/-- Absolute integrability for the entire Fubini interchange. -/
theorem tripleKernel_integrable (n u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (c L : ℝ) (hc : 0 < c) :
    Integrable (tripleKernel n u v c L) ((volume.prod volume).prod (volume.restrict (Ioi 0))) := by
  have huI := (kernel_integrable u hu c (Real.exp (-L)) hc (Real.exp_pos _)).norm
  have hvI := (kernel_integrable v hv c (Real.exp (-L)) hc (Real.exp_pos _)).norm
  have hnI : Integrable (fun x : ℝ => ‖laplaceKernel n ((2 * c : ℝ) : ℂ) x‖)
      (volume.restrict (Ioi 0)) := by
    apply Integrable.norm
    apply integrableOn_laplaceKernel n
    simp
    linarith
  have hbound := (huI.mul_prod hvI).mul_prod hnI
  exact hbound.mono' (tripleKernel_continuous n u v c L hc).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => (norm_tripleKernel n u v c L z).le))

/-- The Laplace factor separates into two shifted vertical kernels. -/
theorem tripleKernel_eq_shift (n u v : ℕ) (c L t w x : ℝ) :
    tripleKernel n u v c L ((t, w), x) =
      (x : ℂ) ^ n * kernel u c (Real.exp (x - L)) t * kernel v c (Real.exp (x - L)) w := by
  rw [kernel_exp_shift, kernel_exp_shift]
  unfold tripleKernel laplaceKernel
  have he : Complex.exp (-(line c t + line c w) * (x : ℂ)) =
      Complex.exp (-line c t * (x : ℂ)) * Complex.exp (-line c w * (x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- The two-line rational main-term integrand before zeta and analytic
Euler factors are restored. -/
noncomputable def modelIntegrand (n u v : ℕ) (c L t w : ℝ) : ℂ :=
  kernel u c (Real.exp (-L)) t * kernel v c (Real.exp (-L)) w *
    (line c t + line c w)⁻¹ ^ (n + 1)

/-- Integrating the Laplace variable first recovers the inverse power of the
sum of the two vertical variables. -/
theorem integral_tripleKernel_laplace (n u v : ℕ) (c L t w : ℝ) (hc : 0 < c) :
    (∫ x : ℝ in Ioi 0, tripleKernel n u v c L ((t, w), x)) =
      (n.factorial : ℂ) * modelIntegrand n u v c L t w := by
  have ha : 0 < (line c t + line c w).re := by simp; linarith
  unfold tripleKernel modelIntegrand
  dsimp only
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
    integral_laplaceKernel n ha]
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- Integrating the two vertical variables first factors into the product of
two shifted vertical kernels. -/
theorem integral_tripleKernel_vertical (n u v : ℕ) (c L x : ℝ) :
    (∫ z : ℝ × ℝ, tripleKernel n u v c L (z, x) ∂(volume.prod volume)) =
      (x : ℂ) ^ n * (∫ t : ℝ, kernel u c (Real.exp (x - L)) t) *
        (∫ w : ℝ, kernel v c (Real.exp (x - L)) w) := by
  have heq : (fun z : ℝ × ℝ => tripleKernel n u v c L (z, x)) =
      fun z => (x : ℂ) ^ n *
        (kernel u c (Real.exp (x - L)) z.1 * kernel v c (Real.exp (x - L)) z.2) := by
    funext z
    rw [tripleKernel_eq_shift]
    ring
  rw [heq, MeasureTheory.integral_const_mul, MeasureTheory.integral_prod_mul]
  ring

/-- Fubini converts the double rational kernel to a one-dimensional
convolution of vertical Mellin kernels. -/
theorem double_model_eq_laplace_convolution (n u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (c L : ℝ) (hc : 0 < c) :
    (∫ t : ℝ, ∫ w : ℝ, modelIntegrand n u v c L t w) =
      (1 / (n.factorial : ℂ)) * ∫ x : ℝ in Ioi 0,
        (x : ℂ) ^ n * (∫ t : ℝ, kernel u c (Real.exp (x - L)) t) *
          (∫ w : ℝ, kernel v c (Real.exp (x - L)) w) := by
  have hI := tripleKernel_integrable n u v hu hv c L hc
  have hfubini :
      (∫ z : ℝ × ℝ, (∫ x : ℝ in Ioi 0, tripleKernel n u v c L (z, x))
        ∂(volume.prod volume)) =
      ∫ x : ℝ in Ioi 0, (∫ z : ℝ × ℝ, tripleKernel n u v c L (z, x)
        ∂(volume.prod volume)) := by
    rw [← MeasureTheory.integral_prod _ hI, MeasureTheory.integral_prod_symm _ hI]
  have hleft :
      (∫ z : ℝ × ℝ, (∫ x : ℝ in Ioi 0, tripleKernel n u v c L (z, x))
        ∂(volume.prod volume)) =
      (n.factorial : ℂ) * ∫ t : ℝ, ∫ w : ℝ, modelIntegrand n u v c L t w := by
    rw [MeasureTheory.integral_prod _ hI.integral_prod_left]
    simp_rw [integral_tripleKernel_laplace n u v c L _ _ hc,
      MeasureTheory.integral_const_mul]
  have hright :
      (∫ x : ℝ in Ioi 0, (∫ z : ℝ × ℝ, tripleKernel n u v c L (z, x)
        ∂(volume.prod volume))) =
      ∫ x : ℝ in Ioi 0,
        (x : ℂ) ^ n * (∫ t : ℝ, kernel u c (Real.exp (x - L)) t) *
          (∫ w : ℝ, kernel v c (Real.exp (x - L)) w) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact integral_tripleKernel_vertical n u v c L x
  rw [hleft, hright] at hfubini
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  exact (mul_comm _ _).trans hfubini

#print axioms kernel_exp_shift
#print axioms vertical_exp_integral
#print axioms norm_tripleKernel
#print axioms tripleKernel_integrable
#print axioms tripleKernel_eq_shift
#print axioms integral_tripleKernel_laplace
#print axioms integral_tripleKernel_vertical
#print axioms double_model_eq_laplace_convolution
end GPY.MellinLaplace
