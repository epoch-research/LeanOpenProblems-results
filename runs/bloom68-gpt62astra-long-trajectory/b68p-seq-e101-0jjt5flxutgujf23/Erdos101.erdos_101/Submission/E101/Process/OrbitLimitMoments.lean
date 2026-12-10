import Mathlib

/-!
# The lower semicontinuous moment inequality for weak convergence

The real version is the layer-cake formula followed by open-set Portmanteau
at each height and Fatou's lemma. Truncation gives the extended nonnegative
version, allowing unbounded counts and the value `∞`. Neither boundedness nor
uniform integrability is required for this one-sided result.
-/

namespace E101.Process
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X] {p : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}

/-- Real-valued nonnegative lower semicontinuous tests, evaluated with the extended integral. -/
theorem weak_lintegral_ofReal_le_liminf (hp : Tendsto p atTop (𝓝 μ)) {f : X → ℝ}
    (hf : LowerSemicontinuous f) (hn : ∀ z, 0 ≤ f z) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂(μ : Measure X) ≤
      atTop.liminf (fun n ↦ ∫⁻ z, ENNReal.ofReal (f z) ∂(p n : Measure X)) := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (.of_forall hn) hf.measurable.aemeasurable]
  exact (lintegral_mono (fun t ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp
    (hf.isOpen_preimage t))).trans (lintegral_liminf_le fun n ↦ Antitone.measurable
      (fun s t hst ↦ measure_mono (fun z hz ↦ lt_of_le_of_lt hst hz)))

/-- Portmanteau for *any* extended nonnegative lower semicontinuous count. -/
theorem weak_lintegral_le_liminf (hp : Tendsto p atTop (𝓝 μ)) {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) :
    ∫⁻ z, f z ∂(μ : Measure X) ≤ atTop.liminf (fun n ↦ ∫⁻ z, f z ∂(p n : Measure X)) := by
  let cut (k : ℕ) (z : X) := min (k : ℝ≥0∞) (f z)
  have heq (z : X) : (⨆ k, cut k z) = f z := by
    change (⨆ k : ℕ, (k : ℝ≥0∞) ⊓ f z) = f z
    rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
  calc
    _ = ∫⁻ z, ⨆ k, cut k z ∂(μ : Measure X) := by simp only [heq]
    _ = ⨆ k, ∫⁻ z, cut k z ∂(μ : Measure X) := lintegral_iSup (fun _ ↦ measurable_const.min hf.measurable)
      (fun _ _ h z ↦ min_le_min_right _ (Nat.cast_le.mpr h))
    _ ≤ _ := ?_
  refine iSup_le fun k ↦ ?_
  have htop : (k : ℝ≥0∞) ≠ ∞ := by finiteness
  have lower := (ENNReal.continuous_truncateToReal htop).comp_lowerSemicontinuous hf
    (ENNReal.monotone_truncateToReal htop)
  have hcut := weak_lintegral_ofReal_le_liminf hp lower (fun _ ↦ ENNReal.truncateToReal_nonneg)
  have recover (z : X) : ENNReal.ofReal (ENNReal.truncateToReal k (f z)) = cut k z :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top htop (min_le_left _ _))
  simp only [Function.comp_apply, recover] at hcut
  exact hcut.trans (liminf_le_liminf (.of_forall fun n ↦ lintegral_mono fun z ↦ min_le_right _ _))

/-- With a finite uniform real bound on nonnegative expectations, the limiting
real observable is actually integrable (not merely bounded in the convention
assigning integral zero to non-integrable functions). -/
theorem weak_integrable_integral_le (hp : Tendsto p atTop (𝓝 μ)) {f : X → ℝ}
    (hf : LowerSemicontinuous f) (hn : ∀ z, 0 ≤ f z) (hi : ∀ n, Integrable f (p n : Measure X))
    {b : ℝ} (hb : ∀ᶠ n in atTop, ∫ z, f z ∂(p n : Measure X) ≤ b) :
    Integrable f (μ : Measure X) ∧ (∫ z, f z ∂(μ : Measure X)) ≤ b := by
  have hbd : ∀ᶠ n in atTop, (∫⁻ z, ENNReal.ofReal (f z) ∂(p n : Measure X)) ≤ ENNReal.ofReal b := by
    filter_upwards [hb] with n h
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall hn)]
    exact ENNReal.ofReal_le_ofReal h
  have h := (weak_lintegral_ofReal_le_liminf hp hf hn).trans ((liminf_le_liminf hbd).trans_eq (liminf_const _))
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hf.measurable.aestronglyMeasurable (.of_forall hn)).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hn) hf.measurable.aestronglyMeasurable]
  obtain ⟨n, hnb⟩ := hb.exists
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg hn).trans hnb) h

end E101.Process
