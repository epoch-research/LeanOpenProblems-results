import FormalConjecturesUtil

/-! # Tail bounds for products of sparse random masks -/

namespace Erdos66

open Real MeasureTheory ProbabilityTheory Finset

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_exp_bounded {X : Ω → ℝ} {B : ℝ} (hm : Measurable X)
    (hX : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc 0 B) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ := by
  refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * B)) ?_
  filter_upwards [hX] with ω h
  rw [Real.norm_of_nonneg (exp_nonneg _), Real.exp_le_exp]
  exact mul_le_mul (le_abs_self _) h.2 h.1 (abs_nonneg _)

private lemma mgf_bounded_mean {X : Ω → ℝ} {B : ℝ} (hB : 0 < B) (hm : Measurable X)
    (hX : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc 0 B) (t : ℝ) :
    mgf X μ t ≤ exp ((exp (t * B) - 1) / B * (∫ ω, X ω ∂μ)) := by
  have hi : Integrable X μ := Integrable.of_bound hm.aestronglyMeasurable B (by
    filter_upwards [hX] with ω h
    simpa [Real.norm_of_nonneg h.1] using h.2)
  let g := (exp (t * B) - 1) / B
  calc
    mgf X μ t ≤ ∫ ω, (1 + g * X ω) ∂μ := by
      apply integral_mono_ae (integrable_exp_bounded hm hX t) ((integrable_const _).add (hi.const_mul _))
      filter_upwards [hX] with ω h
      change exp (t * X ω) ≤ 1 + g * X ω
      have hp : 0 ≤ X ω / B := div_nonneg h.1 hB.le
      have hq : X ω / B ≤ 1 := (div_le_one hB).mpr h.2
      have hc := convexOn_exp.2 (x := (0 : ℝ)) (y := t * B) (Set.mem_univ _) (Set.mem_univ _)
        (sub_nonneg.mpr hq) hp (sub_add_cancel 1 (X ω / B))
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hc
      have hx : X ω / B * (t * B) = t * X ω := by field_simp
      rw [hx] at hc
      refine hc.trans_eq ?_
      dsimp [g]
      field_simp
      ring
    _ = 1 + g * (∫ ω, X ω ∂μ) := by
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]; simp
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

/-- Upper-tail Chernoff bound retaining the mean, rather than the number of summands. -/
theorem sparse_chernoff_upper {X : ι → Ω → ℝ} (s : Finset ι) {B : ℝ} (hB : 0 < B)
    (hm : ∀ i, Measurable (X i)) (hX : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 B)
    (hind : iIndepFun X μ) {t : ℝ} (ht : 0 ≤ t) (C : ℝ) :
    μ.real {ω | C ≤ ∑ i ∈ s, X i ω} ≤
      exp (-t * C + (exp (t * B) - 1) / B * (∑ i ∈ s, ∫ ω, X i ω ∂μ)) := by
  have hi := hind.integrable_exp_mul_sum hm (s := s) (t := t)
    (fun i hi => integrable_exp_bounded (hm i) (hX i hi) t)
  have h := measure_ge_le_exp_mul_mgf C ht hi
  simpa only [Finset.sum_apply] using h.trans (by
    rw [hind.mgf_sum hm, exp_add, Finset.mul_sum, Real.exp_sum]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact Finset.prod_le_prod (fun _ _ => mgf_nonneg) fun i hi =>
      mgf_bounded_mean hB (hm i) (hX i hi) t)

end Erdos66
