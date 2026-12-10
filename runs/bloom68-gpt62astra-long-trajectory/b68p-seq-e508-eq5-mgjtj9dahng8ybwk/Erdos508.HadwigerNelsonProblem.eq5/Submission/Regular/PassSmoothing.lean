import Submission.Regular.Basic

/-! # Local strong convergence of circular averages

On a finite window, only the values one unit beyond the window affect the average.
After cutting off there, self-adjointness identifies the averaged square integral with
pairing the cutoff against its two-step average. The latter tends to zero pointwise:
the translated two-step law has an integrable density with respect to area.
-/

namespace Erdos508.Regular.Pass
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable (R : Rim)

/-- A Borel integrand has a Borel circular average. -/
theorem measurable_avg {f : ℂ → ℝ} (hf : Measurable f) : Measurable (R.avg f) :=
  (hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-- Averaging preserves a uniform bound, since the step law is a probability. -/
theorem norm_avg_le {f : ℂ → ℝ} {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (x : ℂ) : ‖R.avg f x‖ ≤ C := by
  simpa only [Rim.avg, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := R.law) (.of_forall fun d => hb (x + d))

private theorem integrable_avg {f : ℂ → ℝ} (hf : Integrable f) : Integrable (R.avg f) := by
  have h := (measurePreserving_prod_add_swap (volume : Measure ℂ) R.law).integrable_comp_of_integrable
    (hf.comp_snd R.law)
  change Integrable (fun x => ∫ d, f (x + d) ∂ R.law)
  simpa only [Function.comp_apply, add_comm] using h.integral_prod_left

/-- Move one circular average to the opposite factor using area translation and
symmetry of the step law. -/
private theorem avg_symm {f g : ℂ → ℝ} (hmf : Measurable f) (hmg : Measurable g)
    (hf : Integrable f) (hg : Integrable g) (bf : ∀ x, ‖f x‖ ≤ 1) (bg : ∀ x, ‖g x‖ ≤ 1) :
    (∫ x, f x * R.avg g x) = ∫ x, g x * R.avg f x := by
  have swap (u v : ℂ → ℝ) (hu : Integrable u) (mv : Measurable v) (bv : ∀ x, ‖v x‖ ≤ 1) :
      (∫ x, u x * R.avg v x) = ∫ d, ∫ x, u x * v (x + d) ∂volume ∂ R.law := by
    simp_rw [Rim.avg, ← integral_const_mul]
    apply integral_integral_swap
    exact (hu.comp_fst R.law).mul_bdd
      (mv.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (.of_forall fun p => bv (p.1 + p.2))
  rw [swap f g hf hmg bg, swap g f hg hmf bf]
  let : R.law.IsNegInvariant := ⟨R.neg⟩
  calc
    _ = ∫ d, ∫ x, g x * f (x + -d) ∂volume ∂ R.law := by
      apply integral_congr_ae (.of_forall fun d => ?_)
      simpa only [add_neg_cancel_right, mul_comm] using
        (integral_add_right_eq_self (μ := volume) (fun x => g x * f (x + -d)) d)
    _ = _ := integral_neg_eq_self (fun d => ∫ x, g x * f (x + d)) R.law

/-- Each translate of the two-step law gives one `L¹` test, even though the
single-step law need not have an area density. -/
private theorem tendsto_avg_avg {g : ℕ → ℂ → ℝ} (hm : ∀ n, Measurable (g n))
    (hb : ∀ n x, ‖g n x‖ ≤ 1)
    (hw : ∀ t : ℂ → ℝ, Integrable t → Tendsto (fun n => ∫ x, t x * g n x) atTop (𝓝 0))
    (x : ℂ) : Tendsto (fun n => R.avg (R.avg (g n)) x) atTop (𝓝 0) := by
  let ν := Measure.map (fun z : ℂ => x + z) (Measure.conv R.law R.law)
  have hac : ν ≪ volume := by
    simpa only [ν, Measure.conv, map_add_left_eq_self] using R.two_ac.map (measurable_const_add x)
  have havg n : R.avg (R.avg (g n)) x = ∫ y, g n y ∂ν := by
    rw [show ν = Measure.map (fun z : ℂ => x + z) (Measure.conv R.law R.law) from rfl,
      integral_map (measurable_const_add x).aemeasurable (hm n).aestronglyMeasurable,
      integral_conv]
    · simp only [Rim.avg, add_assoc]
    · exact Integrable.of_bound ((hm n).comp (measurable_const_add x)).aestronglyMeasurable 1
        (.of_forall fun z => hb n (x + z))
  simpa only [havg, integral_toReal_rnDeriv_mul hac] using
    hw (fun y => (ν.rnDeriv volume y).toReal) Measure.integrable_toReal_rnDeriv

/-- For a bounded weak-star null sequence, the averages converge strongly in
`L²` on every closed ball. -/
theorem tendsto_avg_sq_on {f : ℕ → ℂ → ℝ} (hm : ∀ n, Measurable (f n))
    (hb : ∀ n x, ‖f n x‖ ≤ 1)
    (hw : ∀ t : ℂ → ℝ, Integrable t → Tendsto (fun n => ∫ x, t x * f n x) atTop (𝓝 0))
    (r : ℝ) : Tendsto (fun n => ∫ x in Metric.closedBall (0 : ℂ) r, (R.avg (f n) x) ^ 2)
      atTop (𝓝 0) := by
  let s := Metric.closedBall (0 : ℂ) (r + 1)
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hfin : volume s < ∞ := measure_closedBall_lt_top
  let g n := s.indicator (f n)
  have gm n : Measurable (g n) := (hm n).indicator hs
  have gb n x : ‖g n x‖ ≤ 1 := (norm_indicator_le_norm_self _ _).trans (hb n x)
  have gi n : Integrable (g n) := (integrable_indicator_iff hs).2 <|
    IntegrableOn.of_bound hfin (hm n).aestronglyMeasurable 1 (.of_forall (hb n))
  have gw (t : ℂ → ℝ) (ht : Integrable t) : Tendsto (fun n => ∫ x, t x * g n x) atTop (𝓝 0) := by
    simpa only [g, ← Set.indicator_mul_right, ← Set.indicator_mul_left] using hw _ (ht.indicator hs)
  have lim x := tendsto_avg_avg R gm gb gw x
  have am n := measurable_avg R (gm n)
  have ab n := norm_avg_le R (gb n)
  have ai n := integrable_avg R (gi n)
  have energy n : (∫ x, (R.avg (g n) x) ^ 2) = ∫ x in s, g n x * R.avg (R.avg (g n)) x := by
    rw [← integral_indicator hs]
    have he : (s.indicator fun x => g n x * R.avg (R.avg (g n)) x) =
        fun x => g n x * R.avg (R.avg (g n)) x := by
      funext x
      by_cases hx : x ∈ s <;> simp [g, hx]
    rw [he]
    simpa only [pow_two] using avg_symm R (am n) (gm n) (ai n) (gi n) (ab n) (gb n)
  have limsq : Tendsto (fun n => ∫ x, (R.avg (g n) x) ^ 2) atTop (𝓝 0) := by
    simp_rw [energy]
    simpa only [Pi.mul_apply, integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := volume.restrict s) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      (fun n => ((gm n).mul (measurable_avg R (am n))).aestronglyMeasurable)
      (integrableOn_const hfin.ne)
      (fun n => .of_forall fun x => by
        rw [Pi.mul_apply, norm_mul]; exact mul_le_one₀ (gb n x) (norm_nonneg _) (norm_avg_le R (ab n) x))
      (.of_forall fun x => bdd_le_mul_tendsto_zero' 1 (.of_forall fun n => gb n x) (lim x))
  have agree n (x : ℂ) (hx : x ∈ Metric.closedBall 0 r) : R.avg (f n) x = R.avg (g n) x := by
    apply integral_congr_ae
    filter_upwards [R.unit_ae] with d hd
    have hxd : x + d ∈ s := mem_closedBall_zero_iff.2 <| (norm_add_le x d).trans <|
      add_le_add (mem_closedBall_zero_iff.1 hx) hd.le
    exact (indicator_of_mem hxd _).symm
  apply squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) limsq
  calc
    _ = ∫ x in Metric.closedBall (0 : ℂ) r, (R.avg (g n) x) ^ 2 :=
      setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x hx => congrArg (· ^ 2) (agree n x hx)
    _ ≤ _ := setIntegral_le_integral (by
      simp only [pow_two]; exact (ai n).mul_bdd (am n).aestronglyMeasurable (.of_forall (ab n)))
      (.of_forall fun x => sq_nonneg _)

/-- The corresponding local `L¹` estimate, by Cauchy–Schwarz on the finite window. -/
theorem tendsto_avg_norm_on {f : ℕ → ℂ → ℝ} (hm : ∀ n, Measurable (f n))
    (hb : ∀ n x, ‖f n x‖ ≤ 1)
    (hw : ∀ t : ℂ → ℝ, Integrable t → Tendsto (fun n => ∫ x, t x * f n x) atTop (𝓝 0))
    (r : ℝ) : Tendsto (fun n => ∫ x in Metric.closedBall (0 : ℂ) r, ‖R.avg (f n) x‖)
      atTop (𝓝 0) := by
  let μ := (volume : Measure ℂ).restrict (Metric.closedBall 0 r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hCS n : (∫ x, ‖R.avg (f n) x‖ ∂μ) ≤
      Real.sqrt (∫ x, (R.avg (f n) x) ^ 2 ∂μ) * Real.sqrt (μ.real univ) := by
    have h2 := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
      (MemLp.of_bound (measurable_avg R (hm n)).aestronglyMeasurable 1
        (.of_forall (norm_avg_le R (hb n)))) (g := fun _ => (1 : ℝ)) (memLp_const 1)
    simpa only [Real.rpow_two, norm_one, one_pow, mul_one, integral_const, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] using h2
  apply squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) hCS
  simpa only [Real.sqrt_zero, zero_mul] using
    ((tendsto_avg_sq_on R hm hb hw r).sqrt.mul_const (Real.sqrt (μ.real univ)))

end Erdos508.Regular.Pass
