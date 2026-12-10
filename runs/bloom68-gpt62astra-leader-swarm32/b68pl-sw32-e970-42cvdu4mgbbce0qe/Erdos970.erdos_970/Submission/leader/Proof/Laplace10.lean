import FormalConjecturesUtil
import Submission.Proof.Meso17

/-!
# The logarithmic moment of the Laplace kernel

After subtracting `log (n+1)`, a function asymptotic to `log ∘ log + c`
contributes `log v + c` at each fixed positive Laplace variable `v`.
The logarithmic moment of the kernel is the derivative of Gamma at one.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Third10

open Filter MeasureTheory Real Set Topology

/-- The logarithmic moment of the unit exponential distribution is `-γ`. -/
theorem laplace_log_moment :
    (∫ v : ℝ in Ioi 0, exp (-v) * log v) = -eulerMascheroniConstant := by
  have heq : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show 0 < (1 : ℂ).re by norm_num)] with z hz
      using Complex.Gamma_eq_integral hz
  have h := ((Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)).congr_of_eventuallyEq heq).unique
    Complex.hasDerivAt_Gamma_one
  apply Complex.ofReal_injective
  simpa only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul, mul_comm (log _),
    integral_complex_ofReal, Complex.ofReal_neg] using h

private lemma laplace_log_integrable : IntegrableOn (fun v : ℝ ↦ exp (-v) * log v) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [laplace_log_moment]
  linarith [one_half_lt_eulerMascheroniConstant]

private lemma centered_tendsto {W : ℝ → ℝ} {c v : ℝ} (hv : 0 < v)
    (hlim : Tendsto (fun x : ℝ ↦ W x - log (log x)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ W (exp (v * ((n : ℝ) + 1))) - log ((n : ℝ) + 1))
      atTop (𝓝 (c + log v)) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  apply ((hlim.comp (tendsto_exp_atTop.comp (hn.const_mul_atTop hv))).add_const (log v)).congr
  intro n
  simp only [Function.comp_apply, log_exp, log_mul hv.ne' (by positivity : (n : ℝ) + 1 ≠ 0)]
  ring

/-- Uniform domination before multiplication by the exponential kernel. -/
private lemma centered_bound {W : ℝ → ℝ} {c K C v t : ℝ} (hv : 0 < v) (ht : 1 ≤ t)
    (hsmall : ∀ x ∈ Icc (1 : ℝ) 4, |W x| ≤ K)
    (hlarge : ∀ x : ℝ, 4 ≤ x → |W x - log (log x) - c| ≤ C) :
    |W (exp (v * t)) - log t| ≤ max (C + |c|) (K + log (log 4)) + |log v| := by
  have ht' := zero_lt_one.trans_le ht
  have hvt := mul_pos hv ht'
  by_cases h : 4 ≤ exp (v * t)
  · have hh := abs_le.mp (hlarge _ h)
    rw [log_exp, log_mul hv.ne' ht'.ne'] at hh
    have hmax := le_max_left (C + |c|) (K + log (log 4))
    exact abs_le.mpr ⟨by linarith only [hh.1, neg_abs_le c, neg_abs_le (log v), hmax],
      by linarith only [hh.2, le_abs_self c, le_abs_self (log v), hmax]⟩
  · have h₄ := (lt_of_not_ge h).le
    have hW := hsmall _ ⟨one_le_exp_iff.mpr hvt.le, h₄⟩
    have hlogs := log_le_log hvt ((le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)).mpr h₄)
    rw [log_mul hv.ne' ht'.ne'] at hlogs
    calc
      _ ≤ |W (exp (v * t))| + |log t| := abs_sub _ _
      _ ≤ K + log t := by rw [abs_of_nonneg (log_nonneg ht)]; exact add_le_add hW le_rfl
      _ ≤ _ := by linarith only [hlogs, neg_abs_le (log v), le_max_right (C + |c|) (K + log (log 4))]

/-- Move a constant outside a centered Laplace integral, using kernel mass one. -/
private lemma laplace_sub_const (f : ℝ → ℝ) (a : ℝ)
    (h : IntegrableOn (fun v : ℝ ↦ exp (-v) * (f v - a)) (Ioi 0)) :
    (∫ v : ℝ in Ioi 0, exp (-v) * (f v - a)) = (∫ v : ℝ in Ioi 0, exp (-v) * f v) - a := by
  have hadd := integral_add h ((integrableOn_exp_neg_Ioi 0).mul_const a)
  simp only [mul_sub, sub_add_cancel, integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
    at hadd ⊢
  linarith only [hadd]

/-- Logarithmic asymptotics of a Laplace average at scale `n+1`.
The vanishing condition below one records the intended application; the integral
itself only samples `W` above one. The bounds `K` and `C` need not be specified
separately as nonnegative. -/
theorem laplace_asympt (W : ℝ → ℝ) (c : ℝ) {K C : ℝ} (hW : Measurable W)
    (_hzero : ∀ x ∈ Ioo (0 : ℝ) 1, W x = 0)
    (hsmall : ∀ x ∈ Icc (1 : ℝ) 4, |W x| ≤ K)
    (hlim : Tendsto (fun x : ℝ ↦ W x - log (log x)) atTop (𝓝 c))
    (hlarge : ∀ x : ℝ, 4 ≤ x → |W x - log (log x) - c| ≤ C) :
    Tendsto (fun n : ℕ ↦ (∫ v : ℝ in Ioi 0, exp (-v) * W (exp (v * ((n : ℝ) + 1)))) +
      log (1 / ((n : ℝ) + 1))) atTop (𝓝 (c - eulerMascheroniConstant)) := by
  let F (n : ℕ) (v : ℝ) := exp (-v) * (W (exp (v * ((n : ℝ) + 1))) - log ((n : ℝ) + 1))
  let A := max (C + |c|) (K + log (log 4))
  let B (v : ℝ) := exp (-v) * (A + |log v|)
  have hE := integrableOn_exp_neg_Ioi 0
  have hL : IntegrableOn (fun v : ℝ ↦ exp (-v) * |log v|) (Ioi 0) := by
    simpa only [IntegrableOn, Real.norm_eq_abs, abs_mul, abs_exp] using laplace_log_integrable.norm
  have hB : IntegrableOn B (Ioi 0) := by
    simpa only [IntegrableOn, B, Pi.add_def, mul_add] using (hE.mul_const A).add hL
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    dsimp only [F]
    fun_prop
  have hFB (n : ℕ) : ∀ᵐ v ∂volume.restrict (Ioi 0), ‖F n v‖ ≤ B v := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv ↦ ?_)
    simp only [F, B, Real.norm_eq_abs, abs_mul, abs_exp]
    exact mul_le_mul_of_nonneg_left (centered_bound hv (by simp : 1 ≤ (n : ℝ) + 1) hsmall hlarge)
      (exp_pos _).le
  have hpt : ∀ᵐ v ∂volume.restrict (Ioi 0), Tendsto (fun n ↦ F n v) atTop
      (𝓝 (exp (-v) * (c + log v))) :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv ↦ (centered_tendsto hv hlim).const_mul _)
  have hd := tendsto_integral_of_dominated_convergence B hF hB hFB hpt
  have hmoment : (∫ v : ℝ in Ioi 0, exp (-v) * (c + log v)) = c - eulerMascheroniConstant := by
    simp only [mul_add, integral_add (hE.mul_const c) laplace_log_integrable, integral_mul_const,
      integral_exp_neg_Ioi_zero, one_mul, laplace_log_moment, sub_eq_add_neg]
  rw [hmoment] at hd
  apply hd.congr
  intro n
  simpa only [F, one_div, log_inv, sub_eq_add_neg] using
    laplace_sub_const (fun v ↦ W (exp (v * ((n : ℝ) + 1)))) (log ((n : ℝ) + 1))
      (hB.mono' (hF n) (hFB n))

end Erdos970.Third10
