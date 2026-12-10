import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Laplace estimates for Newman's argument

The truncated Laplace integral of a bounded measurable function is entire.
The two main bounds control the right-half-plane tail and the left-half-plane
truncated integral after multiplication by `exp (T * s)`.
-/

open Filter MeasureTheory Set Complex
open scoped Topology

namespace Erdos241.PrimeDistribution

noncomputable def truncatedLaplace (g : ℝ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioc 0 T, Complex.exp (-s * t) * g t

noncomputable def laplace (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * g t

lemma integrableOn_laplace {g : ℝ → ℂ} {M : ℝ} (hg : Measurable g)
    (hM : ∀ t, ‖g t‖ ≤ M) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * g t) (Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => Real.exp (-s.re * t) * M) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const M
  apply hb.mono'
  · exact (((Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal)).measurable).mul hg).aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (hM t) (Real.exp_pos _).le

lemma integrableOn_truncatedLaplace {g : ℝ → ℂ} {M : ℝ} (hg : Measurable g)
    (hM : ∀ t, ‖g t‖ ≤ M) (T : ℝ) (s : ℂ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * g t) (Ioc 0 T) := by
  have he : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Ioc 0 T) :=
    ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioc_subset_Icc_self
  exact he.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hM)

/-- The finite Laplace integral is entire in its complex parameter. -/
lemma differentiable_truncatedLaplace {g : ℝ → ℂ} {M : ℝ} (hg : Measurable g)
    (hM : ∀ t, ‖g t‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (truncatedLaplace g T) := by
  intro s
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  let B : ℝ := T * Real.exp ((‖s‖ + 1) * T) * M
  have hbound : ∀ t ∈ Ioc 0 T, ∀ z ∈ Metric.ball s 1,
      ‖(-(t : ℂ) * Complex.exp (-z * t)) * g t‖ ≤ B := by
    intro t ht z hz
    have ht0 : 0 ≤ t := ht.1.le
    have hnormz : ‖z‖ ≤ ‖s‖ + 1 := by
      have hd : ‖z - s‖ < 1 := by simpa [dist_eq_norm] using hz
      calc
        ‖z‖ = ‖z - s + s‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
        _ ≤ ‖s‖ + 1 := by linarith
    have he : (-z * (t : ℂ)).re ≤ (‖s‖ + 1) * T := by
      simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      calc
        -z.re * t ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right
          ((neg_le_abs _).trans (abs_re_le_norm z)) ht0
        _ ≤ (‖s‖ + 1) * T := by gcongr; exact ht.2
    rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht0, norm_exp]
    exact mul_le_mul (mul_le_mul ht.2 (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hT)
      (hM t) (norm_nonneg _) (by positivity)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc 0 T)) (F := fun z t => Complex.exp (-z * t) * g t)
    (F' := fun z t => (-(t : ℂ) * Complex.exp (-z * t)) * g t)
    (bound := fun _ => B) (Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun z =>
      (((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).measurable).mul hg).aestronglyMeasurable)
    (integrableOn_truncatedLaplace hg hM T s)
    (((Complex.continuous_ofReal.neg.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).measurable).mul
      hg).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hbound t ht)
    (integrable_const B)
    (Eventually.of_forall fun t z _ => by
      simpa only [Pi.neg_apply, id_eq, one_mul, mul_one, neg_one_mul, mul_neg_one, mul_neg, neg_mul, mul_comm, mul_left_comm,
        mul_assoc] using
        (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp.mul_const (g t)))
  exact hderiv.2.differentiableAt

lemma laplace_sub_truncated {g : ℝ → ℂ} {M : ℝ} (hg : Measurable g)
    (hM : ∀ t, ‖g t‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) {s : ℂ} (hs : 0 < s.re) :
    laplace g s - truncatedLaplace g T s =
      ∫ t in Ioi T, Complex.exp (-s * t) * g t := by
  have hi := integrableOn_laplace hg hM hs
  have hparts : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ T
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact hT.trans_lt h
  have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact (not_lt_of_ge ht.2) ht'
  have heq := setIntegral_union hdisj measurableSet_Ioi
    (hi.mono_set (by intro t ht; exact ht.1))
    (hi.mono_set (Ioi_subset_Ioi hT))
  rw [← hparts] at heq
  exact sub_eq_iff_eq_add.mpr (heq.trans (add_comm _ _))

lemma norm_exp_mul_laplace_sub_truncated_le {g : ℝ → ℂ} {M : ℝ}
    (hg : Measurable g) (hM : ∀ t, ‖g t‖ ≤ M) {T : ℝ} (hT : 0 ≤ T)
    {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.exp (T * s) * (laplace g s - truncatedLaplace g T s)‖ ≤ M / s.re := by
  rw [laplace_sub_truncated hg hM hT hs, norm_mul, norm_exp]
  have hb : ‖∫ t in Ioi T, Complex.exp (-s * t) * g t‖ ≤
      M * (Real.exp (-s.re * T) / s.re) := by
    have hi : IntegrableOn (fun t : ℝ => M * Real.exp (-s.re * t)) (Ioi T) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) T).const_mul M
    calc
      _ ≤ ∫ t in Ioi T, M * Real.exp (-s.re * t) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards with t
        rw [norm_mul, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM t) (Real.exp_pos _).le
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hs)]
        simp
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [neg_mul, Real.exp_neg, mul_comm s.re T]
  field_simp

lemma norm_exp_mul_truncatedLaplace_le {g : ℝ → ℂ} {M : ℝ}
    (hM : ∀ t, ‖g t‖ ≤ M) {T : ℝ} (hT : 0 ≤ T)
    {s : ℂ} (hs : s.re < 0) :
    ‖Complex.exp (T * s) * truncatedLaplace g T s‖ ≤ M / (-s.re) := by
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have hi : IntegrableOn (fun t : ℝ => M * Real.exp (s.re * (T - t))) (Ioc 0 T) :=
    ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioc_subset_Icc_self
  rw [truncatedLaplace, ← integral_const_mul]
  calc
    _ ≤ ∫ t in Ioc 0 T, M * Real.exp (s.re * (T - t)) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards with t
      rw [← mul_assoc, ← Complex.exp_add, norm_mul, norm_exp]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero,
        neg_re]
      have heq : T * s.re + -s.re * t = s.re * (T - t) := by ring
      rw [heq, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM t) (Real.exp_pos _).le
    _ = M * ∫ t in (0 : ℝ)..T, Real.exp (s.re * t) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hT,
        intervalIntegral.integral_comp_sub_left (fun t => Real.exp (s.re * t)) T]
      simp
    _ ≤ M * ∫ t : ℝ in Ioi 0, Real.exp (s.re * t) := by
      apply mul_le_mul_of_nonneg_left _ hM0
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set (integrableOn_exp_mul_Ioi hs 0)
        (Eventually.of_forall fun t => (Real.exp_pos _).le)
        (Eventually.of_forall fun t ht => ht.1)
    _ = _ := by rw [integral_exp_mul_Ioi hs]; simp [div_eq_mul_inv, mul_comm]

end Erdos241.PrimeDistribution
