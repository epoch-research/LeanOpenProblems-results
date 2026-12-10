import Submission.HNLocal.TraceAC

namespace HNLocal.Trace
open Set MeasureTheory Filter Metric Complex
open scoped ENNReal Topology symmDiff

noncomputable abbrev period : ℝ := 2 * Real.pi
noncomputable abbrev angular : Measure ℝ := volume.restrict (Ioc 0 period)

noncomputable abbrev val (S : Set ℂ) := S.indicator (fun _ => (1:ℝ))

theorem mass_integral (S : Set ℂ) (x : ℂ) : mass S x = period⁻¹ * ∫ t, val S (x + phase t) ∂angular := by
  simp [mass, Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le, circleMap, phase]

theorem angular_measure_eq {S : Set ℂ} (hS : MeasurableSet S) (x : ℂ) :
    angular {t | x + phase t ∈ S} = ENNReal.ofReal (period * mass S x) := by
  have hm : MeasurableSet {t | x + phase t ∈ S} := hS.preimage (by fun_prop : Measurable (fun t => x + phase t))
  have hh : (fun t => val S (x+phase t)) = {t | x + phase t ∈ S}.indicator 1 := by
    funext t; by_cases h : x+phase t ∈ S <;> simp [val, h]
  rw [mass_integral, hh, integral_indicator_one hm, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem mass_nonneg (S : Set ℂ) (x : ℂ) : 0 ≤ mass S x :=
  Real.circleAverage_nonneg_of_nonneg fun z _ => Set.indicator_nonneg (fun _ _ => zero_le_one) z

@[fun_prop] theorem mass_measurable {S : Set ℂ} (hS : MeasurableSet S) : Measurable (mass S) := by
  simp_rw [funext (mass_integral S)]
  apply Measurable.const_mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (ν := angular) (f := fun u : ℂ × ℝ => val S (u.1 + phase u.2))
  exact (measurable_const.indicator hS |>.comp (by fun_prop : Measurable (fun u : ℂ × ℝ => u.1 + phase u.2))).stronglyMeasurable

theorem mass_zero_of_mem {S : Set ℂ} (hS : Independent S) {x : ℂ} (hx : x ∈ S) : mass S x = 0 := by
  rw [mass]; apply Real.circleAverage_const_on_circle
  intro y hy
  apply indicator_of_notMem
  intro hy'
  exact (hS y hy' x hx) (by simpa [dist_eq_norm] using hy)

@[simp] theorem mem_lists {C : Ink → Set ℂ} {p t i} : i ∈ lists C p t ↔ mass (C i) (p + phase t) = 0 := by
  simp [lists]

theorem measurableSet_mem_lists {C : Ink → Set ℂ} (hm : ∀ i, MeasurableSet (C i)) (p : ℂ) (i : Ink) :
    MeasurableSet {t | i ∈ lists C p t} := by
  simp_rw [mem_lists]; exact measurableSet_eq_fun ((mass_measurable (hm i)).comp (by fun_prop)) measurable_const

theorem ae_rim_of_ae {P : ℂ → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ x : ℂ, ∀ᵐ t : ℝ, P (x + phase t) := by
  have hh : Measure.QuasiMeasurePreserving (fun u : ℂ × ℝ => u.1 + phase u.2) volume volume :=
    QuasiMeasurePreserving.prod_of_left (by fun_prop) (.of_forall fun t =>
      (measurePreserving_add_right volume (phase t)).quasiMeasurePreserving)
  exact Measure.ae_ae_of_ae_prod (hh.ae h)

theorem ae_of_ae_angular {P : ℝ → Prop} (hp : Function.Periodic P period) (h : ∀ᵐ t ∂angular, P t) :
    ∀ᵐ t : ℝ, P t := by
  have h' := (ae_restrict_iff' measurableSet_Ioc).1 h
  have hs : ∀ k : ℤ, ∀ᵐ t : ℝ, t - k • period ∈ Ioc 0 period → P (t - k • period) :=
    fun k => (measurePreserving_sub_right volume (k • period)).quasiMeasurePreserving.ae h'
  filter_upwards [ae_all_iff.2 hs] with t ht
  let k := toIocDiv Real.two_pi_pos 0 t
  rw [← hp.sub_zsmul_eq k]
  apply ht k
  simpa only [k, toIocMod, zero_add] using (toIocMod_mem_Ioc Real.two_pi_pos 0 t)

/-- Local continuity in measure of translated bounded planar tests, before applying the
absolutely continuous two-angle sum. -/
theorem translate_symmDiff {S : Set ℂ} (hS : MeasurableSet S) (hfin : volume S ≠ ∞) (p : ℂ) :
    Tendsto (fun x : ℂ => volume (((fun z => x+z) ⁻¹' S) ∆ ((fun z => p+z) ⁻¹' S))) (𝓝 p) (𝓝 0) := by
  let f : ℂ → C(ℂ,ℂ) := fun a => ⟨fun z => a+z, by fun_prop⟩
  apply tendsto_measure_symmDiff_preimage_nhds_zero (f := f) (g := f p) (μ := volume) (ν := volume)
    ((ContinuousMap.continuous_of_continuous_uncurry f (by change Continuous (fun u : ℂ × ℂ => u.1 + u.2); fun_prop)).tendsto p)
  · exact .of_forall fun a => measurePreserving_add_left volume a
  · exact measurePreserving_add_left volume p
  · exact hS.nullMeasurableSet
  · exact hfin

end HNLocal.Trace
