import Submission.Regular.Basic
import Submission.Regular.PassSmoothing

/-! # Passing the local list and incidence constraints to weak limits

On a bounded window the averaged bits converge strongly. This handles the varying
factor in the incidence pairing; the remaining term is a single weak-star test.
-/

namespace Erdos508.Regular
open MeasureTheory Set Filter Topology
open Pass (measurable_avg norm_avg_le tendsto_avg_norm_on)

private abbrev window (N : ℕ) := Metric.closedBall (0 : ℂ) (N + 1 : ℝ)

private theorem ae_of_ae_window {p : ℂ → Prop}
    (h : ∀ N, ∀ᵐ x ∂volume.restrict (window N), p x) : ∀ᵐ x : ℂ, p x := by
  have h' (N : ℕ) := (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).1 (h N)
  filter_upwards [ae_all_iff.2 h'] with x hx
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  exact hx N (mem_closedBall_zero_iff.2 (by linarith))

private theorem measurable_bit {c : Coloring} (hc : Measurable c) (i : Name) : Measurable (bit c i) :=
  Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const measurable_const

private theorem bit_bounds (c : Coloring) (i : Name) (x : ℂ) : bit c i x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : c x = i <;> simp [bit, h]

private theorem norm_le_one_of_unit {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ‖y‖ ≤ 1 :=
  (Real.norm_of_nonneg hy.1).trans_le hy.2

private theorem integrable_unit {μ : Measure ℂ} [IsFiniteMeasure μ] {f : ℂ → ℝ}
    (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall hb)

/-- Test the bits on the intersection of the ban with each finite window. -/
private theorem allowed_of_weak (V : Bans) (hV : ∀ i, MeasurableSet (V i))
    (c : ℕ → Coloring) (hall : ∀ n, ∀ᵐ x : ℂ, x ∉ V (c n x))
    (F : Masks) (hF : UnitMasks F) (hw : Weak (fun n => bit (c n)) F) (i : Name) :
    ∀ᵐ x : ℂ, x ∈ V i → F i x = 0 := by
  apply ae_of_ae_window
  intro N
  let s := window N ∩ V i
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet.inter (hV i)
  have hfin : volume s < ⊤ := (measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top
  have hz n : (∫ x in s, bit (c n) i x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (hall n)] with x hxs ha
    have hcx : c n x ≠ i := fun he => ha (he ▸ hxs.2)
    simp [bit, hcx]
  have ht : Tendsto (fun n => ∫ x in s, bit (c n) i x) atTop (𝓝 (∫ x in s, F i x)) := by
    simpa only [← Set.indicator_mul_left, one_mul, integral_indicator hs] using
      hw i (s.indicator (fun _ => (1 : ℝ))) ((integrableOn_const hfin.ne).integrable_indicator hs)
  have hzF : (∫ x in s, F i x) = 0 := tendsto_nhds_unique ht (by
    simp only [hz]; exact tendsto_const_nhds)
  have heq := (integral_eq_zero_iff_of_nonneg (fun x => (hF.bounds i x).1)
    (IntegrableOn.of_bound hfin (hF.meas i).aestronglyMeasurable 1
      (.of_forall fun x => norm_le_one_of_unit (hF.bounds i x)))).1 hzF
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' hs).1 heq),
    ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx hxN
  exact fun hxV => hx ⟨hxN, hxV⟩

/-- For unit-valued masks, the local quadratic incidence functional is sequentially
continuous for the given weak-star convergence. -/
private theorem tendsto_incidence (R : Rim) {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (mu : ∀ n, Measurable (u n)) (bu : ∀ n x, u n x ∈ Icc (0 : ℝ) 1)
    (mv : Measurable v) (bv : ∀ x, v x ∈ Icc (0 : ℝ) 1)
    (hw : ∀ t : ℂ → ℝ, Integrable t →
      Tendsto (fun n => ∫ x, t x * u n x) atTop (𝓝 (∫ x, t x * v x))) (N : ℕ) :
    Tendsto (fun n => ∫ x in window N, u n x * R.avg (u n) x) atTop
      (𝓝 (∫ x in window N, v x * R.avg v x)) := by
  let f n x := u n x - v x
  have nu n x := norm_le_one_of_unit (bu n x)
  have nv x := norm_le_one_of_unit (bv x)
  have fm n : Measurable (f n) := (mu n).sub mv
  have fb n x : ‖f n x‖ ≤ 1 := by
    change |u n x - v x| ≤ 1
    exact abs_le.2 ⟨by linarith [(bu n x).1, (bv x).2], by linarith [(bu n x).2, (bv x).1]⟩
  have fw (t : ℂ → ℝ) (ht : Integrable t) : Tendsto (fun n => ∫ x, t x * f n x) atTop (𝓝 0) := by
    have split n : (∫ x, t x * f n x) = (∫ x, t x * u n x) - ∫ x, t x * v x := by
      simp_rw [f, mul_sub]; exact integral_sub (ht.mul_bdd (mu n).aestronglyMeasurable (.of_forall (nu n)))
        (ht.mul_bdd mv.aestronglyMeasurable (.of_forall nv))
    simpa only [split, sub_self] using (hw t ht).sub_const (∫ x, t x * v x)
  have sub_avg n x : R.avg (f n) x = R.avg (u n) x - R.avg v x :=
    integral_sub (integrable_unit ((mu n).comp (measurable_const_add x)) (fun d => nu n (x + d)))
      (integrable_unit (mv.comp (measurable_const_add x)) (fun d => nv (x + d)))
  let μ := (volume : Measure ℂ).restrict (window N)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have ia n : Integrable (R.avg (f n)) μ := integrable_unit (measurable_avg R (fm n)) (norm_avg_le R (fb n))
  have iv : Integrable (R.avg v) μ := integrable_unit (measurable_avg R mv) (norm_avg_le R nv)
  have small : Tendsto (fun n => ∫ x, u n x * R.avg (f n) x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => norm_integral_le_of_norm_le (ia n).norm ?_)
      (tendsto_avg_norm_on R fm fb fw (N + 1 : ℝ))
    exact .of_forall fun x => (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (nu n x))
  have hB : MeasurableSet (window N) := Metric.isClosed_closedBall.measurableSet
  have fixed : Tendsto (fun n => ∫ x, R.avg v x * u n x ∂μ) atTop (𝓝 (∫ x, R.avg v x * v x ∂μ)) := by
    simpa only [← Set.indicator_mul_left, integral_indicator hB] using
      hw ((window N).indicator (R.avg v)) (IntegrableOn.integrable_indicator iv hB)
  have split n : (∫ x in window N, u n x * R.avg (u n) x) =
      (∫ x, u n x * R.avg (f n) x ∂μ) + ∫ x, R.avg v x * u n x ∂μ := by
    rw [← integral_add ((ia n).bdd_mul (mu n).aestronglyMeasurable (.of_forall (nu n)))
      (iv.mul_bdd (mu n).aestronglyMeasurable (.of_forall (nu n)))]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [sub_avg]; ring
  simpa only [split, zero_add, mul_comm] using small.add fixed

/-- The single-name incidence is a nonnegative part of the error. -/
private theorem bit_incidence_le_err (R : Rim) {c : Coloring} (hc : Measurable c) (i : Name) (N : ℕ) :
    (∫ x in window N, bit c i x * R.avg (bit c i) x) ≤ R.err c N := by
  let k (p : ℂ × ℂ) : ℝ := if c p.1 = c (p.1 + p.2) then 1 else 0
  have km : Measurable k := Measurable.ite (measurableSet_eq_fun (hc.comp measurable_fst)
    (hc.comp (measurable_fst.add measurable_snd))) measurable_const measurable_const
  have kb (p : ℂ × ℂ) : ‖k p‖ ≤ 1 := by dsimp [k]; split <;> simp
  let μ := (volume : Measure ℂ).restrict (window N)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have ki : Integrable k (μ.prod R.law) := Integrable.of_bound km.aestronglyMeasurable 1 (.of_forall kb)
  change _ ≤ ∫ x, ∫ d, k (x, d) ∂ R.law ∂μ
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (bit_bounds c i x).1
    (integral_nonneg fun d => (bit_bounds c i (x + d)).1)) ki.integral_prod_left (.of_forall fun x => ?_)
  by_cases hx : c x = i
  · simp [bit, k, Rim.avg, hx, eq_comm]
  · simp only [bit, hx, if_false, zero_mul]
    exact integral_nonneg fun d => by dsimp [k]; split <;> norm_num

/-- The limiting quadratic incidence vanishes on each window. By nonnegativity,
both integrations then give almost-everywhere zero. -/
private theorem proper_of_weak (R : Rim) (c : ℕ → Coloring) (hc : ∀ n, Measurable (c n))
    (F : Masks) (hF : UnitMasks F) (hw : Weak (fun n => bit (c n)) F)
    (herr : ∀ N, Tendsto (fun n => R.err (c n) N) atTop (𝓝 0)) (i : Name) :
    ∀ᵐ x : ℂ, ∀ᵐ d ∂ R.law, F i x * F i (x + d) = 0 := by
  have b x := norm_le_one_of_unit (hF.bounds i x)
  have nn x : 0 ≤ F i x * R.avg (F i) x := mul_nonneg (hF.bounds i x).1
    (integral_nonneg fun d => (hF.bounds i (x + d)).1)
  apply ae_of_ae_window
  intro N
  have hlim := tendsto_incidence R (fun n => measurable_bit (hc n) i) (fun n => bit_bounds (c n) i)
    (hF.meas i) (hF.bounds i) (hw i) N
  have hz : (∫ x in window N, F i x * R.avg (F i) x) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' hlim (herr N) fun n => bit_incidence_le_err R (hc n) i N)
      (integral_nonneg nn)
  have hi : IntegrableOn (fun x => F i x * R.avg (F i) x) (window N) :=
    IntegrableOn.of_bound measure_closedBall_lt_top ((hF.meas i).mul (measurable_avg R (hF.meas i))).aestronglyMeasurable
      1 (.of_forall fun x => (norm_mul_le ..).trans (mul_le_one₀ (b x) (norm_nonneg _) (norm_avg_le R b x)))
  filter_upwards [(integral_eq_zero_iff_of_nonneg nn hi).1 hz] with x hx
  have hi' := integrable_unit (μ := R.law) ((hF.meas i).comp (measurable_const_add x)) (fun d => b (x + d))
  apply (integral_eq_zero_iff_of_nonneg (fun d => mul_nonneg (hF.bounds i x).1 (hF.bounds i (x + d)).1)
    (hi'.const_mul (F i x))).1
  rw [integral_const_mul]; exact hx

/-- A weak-star limit of admissible color indicators with vanishing errors on all
finite windows is a feasible family of masks. -/
theorem feasible_of_weak (R : Rim) (V : Bans) (hV : ∀ i, MeasurableSet (V i))
    (c : ℕ → Coloring) (hc : ∀ n, Measurable (c n)) (hall : ∀ n, ∀ᵐ x : ℂ, x ∉ V (c n x))
    (F : Masks) (hF : UnitMasks F) (hw : Weak (fun n => bit (c n)) F)
    (herr : ∀ N, Tendsto (fun n => R.err (c n) N) atTop (𝓝 0)) : Feasible R V F where
  toUnitMasks := hF
  allowed := allowed_of_weak V hV c hall F hF hw
  proper := proper_of_weak R c hc F hF hw herr

end Erdos508.Regular
