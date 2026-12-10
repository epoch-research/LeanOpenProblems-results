import Submission.HNLocal.TraceRoots
import Submission.HNLocal.TraceSum

namespace HNLocal.Trace
open Set MeasureTheory Filter Metric Complex
open scoped ENNReal Topology

theorem mass_le_one {S : Set ℂ} (hS : MeasurableSet S) (x : ℂ) : mass S x ≤ 1 := by
  have h := ENNReal.toReal_mono (measure_ne_top angular univ) (measure_mono ({t : ℝ | x + phase t ∈ S}.subset_univ))
  rw [angular_measure_eq hS, ENNReal.toReal_ofReal (mul_nonneg Real.two_pi_pos.le (mass_nonneg _ _))] at h
  have h' : (angular univ).toReal = period := by
    simp [angular, Real.volume_Ioc, Real.pi_pos.le]
  rw [h'] at h
  nlinarith [Real.two_pi_pos]

/-- L¹ continuity on the rim at *every* center, with angles integrated over one period. -/
theorem mass_trace_L1 {S : Set ℂ} (hS : MeasurableSet S) (p : ℂ) :
    Tendsto (fun x : ℂ => ∫ t, |mass S (x+phase t) - mass S (p+phase t)| ∂angular) (𝓝 p) (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro x hx
  obtain ⟨k,_,ha⟩ := trace_subseq (C := fun _ => S) (fun _ => hS) hx
  refine ⟨k,?_⟩
  have ht : ∀ᵐ t ∂angular, Tendsto (fun n => |mass S (x (k n) + phase t) - mass S (p+phase t)|) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae ha] with t ht
    simpa only [sub_self, abs_zero] using ((ht 0).sub_const (mass S (p+phase t))).abs
  have hh := tendsto_integral_of_dominated_convergence (fun _ => 1) (f := fun _ => (0:ℝ))
    (F := fun n t => |mass S (x (k n)+phase t) - mass S (p+phase t)|) (μ := angular)
    (fun n => (show Measurable _ by fun_prop).aestronglyMeasurable) (integrable_const _) (by
      intro n; apply ae_of_all; intro t
      simp only [Real.norm_eq_abs,abs_abs,abs_le]; constructor <;> linarith
        [mass_nonneg S (x (k n)+phase t), mass_nonneg S (p+phase t), mass_le_one hS (x (k n)+phase t), mass_le_one hS (p+phase t)]) ht
  simpa using hh

/-- All actual core colors along a moving rim lie in the nominal list outside a set of
angular measure tending to zero. No assumption of planar-typicality at `p` is made. -/
theorem actual_error {C : Ink → Set ℂ} (hC : Core C) (p : ℂ) :
    Tendsto (fun x : ℂ => angular {t | ∃ i, x + phase t ∈ C i ∧ i ∉ lists C p t}) (𝓝 p) (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro x hx
  obtain ⟨k,_,ha⟩ := trace_subseq hC.meas hx
  let E (n : ℕ) := {t : ℝ | ∃ i, x (k n) + phase t ∈ C i ∧ i ∉ lists C p t}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    simp only [E, ofPred_exists]; apply MeasurableSet.iUnion; intro i
    exact ((hC.meas i).preimage (by fun_prop)).inter (measurableSet_mem_lists hC.meas p i).compl
  have h0 : ∀ᵐ t ∂angular, ∀ᶠ n in atTop, t ∉ E n := by
    filter_upwards [ae_restrict_of_ae ha] with t ht
    have hv (i : Ink) : ∀ᶠ n in atTop, i ∉ lists C p t → x (k n) + phase t ∉ C i := by
      by_cases hi : i ∈ lists C p t
      · simp [hi]
      · filter_upwards [(ht i).eventually_ne (mt mem_lists.mpr hi)] with n hn _ hc
        exact hn (mass_zero_of_mem (hC.indep i) hc)
    filter_upwards [eventually_all.2 hv] with n hn ⟨i,hi,hbad⟩; exact hn i hbad hi
  refine ⟨k,?_⟩
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => 1) (f := fun _ => (0:ℝ))
    (F := fun n => (E n).indicator 1) (μ := angular)
    (fun n => (measurable_one.indicator (hE n)).aestronglyMeasurable) (integrable_const _) (by
      intro n; apply ae_of_all; intro t; by_cases ht : t ∈ E n <;> simp [ht]) (by
      filter_upwards [h0] with t ht
      exact tendsto_const_nhds.congr' (ht.mono fun n hn => (indicator_of_notMem hn _).symm))
  have hreal : Tendsto (fun n => angular.real (E n)) atTop (𝓝 0) := by simpa [integral_indicator_one (hE _)] using hlim
  change Tendsto (fun n => angular (E n)) atTop (𝓝 0)
  simpa only [Function.comp_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top angular _), ENNReal.ofReal_zero]
    using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal

end HNLocal.Trace
