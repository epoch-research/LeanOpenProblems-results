import Submission.GPY.BetaConstants
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laplace transforms of polynomial weights for complex parameters

For every complex parameter with positive real part, the Laplace transform
of `x^n` on `(0,∞)` is `n! / a^(n+1)`.  The proof uses absolute
integrability and improper integration by parts.  This supplies the inverse
sum kernel in GPY's model double Mellin integral.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 4000000
namespace GPY.ComplexLaplace

/-- Polynomial times a decaying complex exponential. -/
noncomputable def laplaceKernel (n : ℕ) (a : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ n * Complex.exp (-a * (x : ℂ))

theorem laplaceKernel_continuous (n : ℕ) (a : ℂ) : Continuous (laplaceKernel n a) := by
  unfold laplaceKernel
  fun_prop

/-- On the positive axis, the complex norm is the corresponding real
exponential-decay kernel. -/
theorem norm_laplaceKernel (n : ℕ) (a : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖laplaceKernel n a x‖ = x ^ n * Real.exp (-a.re * x) := by
  rw [laplaceKernel, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx, Complex.norm_exp]
  simp

/-- Absolute convergence of the complex Laplace integral. -/
theorem integrableOn_laplaceKernel (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (laplaceKernel n a) (Ioi 0) := by
  have hreal : IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-a.re * x)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := (n : ℝ)) (b := a.re)
      (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) (by norm_num) ha
    simpa only [Real.rpow_one, Real.rpow_natCast] using h
  apply (integrable_norm_iff (laplaceKernel_continuous n a).aestronglyMeasurable).mp
  apply hreal.congr_fun _ measurableSet_Ioi
  intro x hx
  exact (norm_laplaceKernel n a hx.le).symm

/-- The exponential wins over each fixed power at infinity. -/
theorem tendsto_laplaceKernel_atTop (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    Tendsto (laplaceKernel n a) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) a.re ha
  simp only [Real.rpow_natCast] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (norm_laplaceKernel n a hx).symm

/-- The order-zero Laplace integral. -/
theorem integral_laplaceKernel_zero {a : ℂ} (ha : 0 < a.re) :
    (∫ x : ℝ in Ioi 0, laplaceKernel 0 a x) = a⁻¹ := by
  have h := integral_exp_mul_complex_Ioi (a := -a) (by simpa using neg_neg_of_pos ha) 0
  simpa [laplaceKernel, one_div] using h

/-- The exact recurrence for polynomial Laplace integrals. -/
theorem integral_laplaceKernel_succ (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    (∫ x : ℝ in Ioi 0, laplaceKernel (n + 1) a x) =
      ((n + 1 : ℕ) : ℂ) / a * (∫ x : ℝ in Ioi 0, laplaceKernel n a x) := by
  let u : ℝ → ℂ := fun x => (x : ℂ) ^ (n + 1)
  let u' : ℝ → ℂ := fun x => ((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ n
  let v : ℝ → ℂ := fun x => Complex.exp (-a * (x : ℂ))
  let v' : ℝ → ℂ := fun x => -a * Complex.exp (-a * (x : ℂ))
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x := by
    intro x hx
    have h := ((hasDerivAt_id x).ofReal_comp).pow (n + 1)
    simpa only [u, u', Pi.pow_def, id_eq, Nat.add_sub_cancel, Complex.ofReal_one, mul_one] using h
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x hx
    have h := (((hasDerivAt_id x).ofReal_comp.const_mul (-a)).cexp)
    simpa only [v, v', id_eq, Complex.ofReal_one, mul_one, mul_comm] using h
  have hu'v : IntegrableOn (u' * v) (Ioi 0) := by
    have heq : u' * v = fun x => (((n + 1 : ℕ) : ℂ)) * laplaceKernel n a x := by
      funext x
      simp only [Pi.mul_apply, u', v, laplaceKernel]
      ring
    rw [heq]
    exact (integrableOn_laplaceKernel n ha).const_mul _
  have huv' : IntegrableOn (u * v') (Ioi 0) := by
    have heq : u * v' = fun x => -a * laplaceKernel (n + 1) a x := by
      funext x
      simp only [Pi.mul_apply, u, v', laplaceKernel]
      ring
    rw [heq]
    exact (integrableOn_laplaceKernel (n + 1) ha).const_mul _
  have hzero : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (u * v) := by dsimp [u, v]; fun_prop
    have h : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 ((u * v) 0)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [u, v] using h
  have hinfty : Tendsto (u * v) atTop (𝓝 0) := by
    change Tendsto (laplaceKernel (n + 1) a) atTop (𝓝 0)
    exact tendsto_laplaceKernel_atTop (n + 1) ha
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinfty
  have hleft : (∫ x : ℝ in Ioi 0, u x * v' x) =
      -a * ∫ x : ℝ in Ioi 0, laplaceKernel (n + 1) a x := by
    rw [← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [u, v', laplaceKernel]
    ring
  have hright : (∫ x : ℝ in Ioi 0, u' x * v x) =
      ((n + 1 : ℕ) : ℂ) * ∫ x : ℝ in Ioi 0, laplaceKernel n a x := by
    rw [← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [u', v, laplaceKernel]
    ring
  rw [hleft, hright] at h
  simp only [sub_self, zero_sub] at h
  have ha0 : a ≠ 0 := Complex.ne_zero_of_re_pos ha
  field_simp
  linear_combination -h

/-- The Laplace transform of a natural power, for arbitrary complex `a`
with positive real part. -/
theorem integral_laplaceKernel (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    (∫ x : ℝ in Ioi 0, laplaceKernel n a x) = (n.factorial : ℂ) / a ^ (n + 1) := by
  induction n with
  | zero => simpa using integral_laplaceKernel_zero ha
  | succ n ih =>
    rw [integral_laplaceKernel_succ n ha, ih, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    ring

#print axioms integrableOn_laplaceKernel
#print axioms tendsto_laplaceKernel_atTop
#print axioms integral_laplaceKernel_zero
#print axioms integral_laplaceKernel_succ
#print axioms integral_laplaceKernel
end GPY.ComplexLaplace
