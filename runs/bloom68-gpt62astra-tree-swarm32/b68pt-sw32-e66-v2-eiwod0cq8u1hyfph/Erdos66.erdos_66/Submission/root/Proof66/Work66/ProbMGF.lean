import FormalConjecturesUtil

/-! Chernoff bounds for finite sums of independent random variables in the unit interval. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

private theorem prob_exp_chord (t x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.exp (t * x) ≤ 1 + (Real.exp t - 1) * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx₁) hx₀ (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm t x]
  linarith

private theorem prob_bdd_exp_int (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hm : Measurable f) (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * f ω)) μ := by
  refine Integrable.of_bound ((hm.const_mul t).exp.aestronglyMeasurable) (Real.exp |t|) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (le_abs_self (t * f ω)).trans (by
    rw [abs_mul, abs_of_nonneg (hb ω).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb ω).2 (abs_nonneg t))

private theorem prob_mgf_sum_le (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) (t : ℝ) :
    mgf (∑ i, X i) μ t ≤ Real.exp ((Real.exp t - 1) * ∑ i, ∫ ω, X i ω ∂μ) := by
  rw [hi.mgf_sum hm Finset.univ, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ ↦ mgf_nonneg) fun i _ ↦ ?_
  have hI : Integrable (X i) μ := Integrable.of_bound (hm i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hb i ω).1]
                                             using (hb i ω).2)
  have hIa := hI.const_mul (Real.exp t - 1)
  calc
    mgf (X i) μ t ≤ ∫ ω, 1 + (Real.exp t - 1) * X i ω ∂μ :=
      integral_mono (prob_bdd_exp_int μ (X i) (hm i) (hb i) t) ((integrable_const 1).add hIa)
        (fun ω ↦ prob_exp_chord t (X i ω) (hb i ω).1 (hb i ω).2)
    _ = 1 + (Real.exp t - 1) * ∫ ω, X i ω ∂μ := by
      rw [integral_add (integrable_const 1) hIa, integral_const_mul]; simp
    _ ≤ _ := by
      rw [add_comm]
      exact Real.add_one_le_exp _

theorem prob_sum_ge_le_exp (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) (t u : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | u ≤ ∑ i, X i ω} ≤
      Real.exp (-t * u + (Real.exp t - 1) * ∑ i, ∫ ω, X i ω ∂μ) := by
  rw [Real.exp_add]
  have hint := hi.integrable_exp_mul_sum (t := t) (s := Finset.univ) hm
    (fun i _ ↦ prob_bdd_exp_int μ (X i) (hm i) (hb i) t)
  simpa only [Finset.sum_apply] using (measure_ge_le_exp_mul_mgf u ht hint).trans
    (mul_le_mul_of_nonneg_left (prob_mgf_sum_le μ X hm hi hb t) (Real.exp_pos _).le)

theorem prob_sum_le_le_exp (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) (t u : ℝ) (ht : t ≤ 0) :
    μ.real {ω | ∑ i, X i ω ≤ u} ≤
      Real.exp (-t * u + (Real.exp t - 1) * ∑ i, ∫ ω, X i ω ∂μ) := by
  rw [Real.exp_add]
  have hint := hi.integrable_exp_mul_sum (t := t) (s := Finset.univ) hm
    (fun i _ ↦ prob_bdd_exp_int μ (X i) (hm i) (hb i) t)
  simpa only [Finset.sum_apply] using (measure_le_le_exp_mul_mgf u ht hint).trans
    (mul_le_mul_of_nonneg_left (prob_mgf_sum_le μ X hm hi hb t) (Real.exp_pos _).le)

end Erdos66
