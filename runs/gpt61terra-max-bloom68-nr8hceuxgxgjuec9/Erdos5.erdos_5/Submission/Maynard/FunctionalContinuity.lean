import Submission.Maynard.SmoothIntegration

/-!
# Stability of the simplex mass and slice functionals

A uniformly bounded sequence of continuous functions that converges almost
everywhere has convergent unit-cube mass and squared coordinate-slice
functionals.  The fiber statement is obtained by the measure-preserving
coordinate insertion and Fubini.  This generic dominated-convergence lemma
is independent of the particular profile and of prime distribution.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.FunctionalContinuity

open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.SmoothIntegration

/-- The coordinate integral of a continuous function is measurable in
the remaining coordinates. -/
theorem measurable_coordSlice {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → ℝ) → ℝ) (hf : Continuous f) :
    Measurable (coordSlice m i f) := by
  have hc : Continuous (fun z : (Fin m → ℝ) × ℝ =>
      (i.insertNth z.2 z.1 : Fin (m + 1) → ℝ)) := by
    fun_prop
  have hmeas : Measurable (fun z : (Fin m → ℝ) × ℝ => f (i.insertNth z.2 z.1)) :=
    (hf.comp hc).measurable
  exact (hmeas.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Set.Ioc 0 1))).measurable

/-- A coordinate slice of a `[0,1]`-valued function has absolute value at
most one. -/
theorem coordSlice_norm_le_one {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (x : Fin m → ℝ) : ‖coordSlice m i f x‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1))
    (f := fun t : ℝ => f (i.insertNth t x)) (C := (1 : ℝ))
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf _).1]
      exact (hf _).2)
  have hmeasure : ((volume : Measure ℝ).restrict (Set.Ioc 0 1)).real Set.univ = 1 := by
    simp [Measure.real, Real.volume_Ioc]
  simpa only [coordSlice, hmeasure, mul_one] using h

/-- The unit-cube mass is continuous under bounded almost-everywhere
convergence of continuous approximants. -/
theorem tendsto_unitMass {k : ℕ} (g : ℕ → (Fin k → ℝ) → ℝ)
    (f : (Fin k → ℝ) → ℝ) (hcont : ∀ n, Continuous (g n))
    (hbound : ∀ n x, 0 ≤ g n x ∧ g n x ≤ 1)
    (hae : ∀ᵐ x : Fin k → ℝ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => unitMass k (g n)) atTop (𝓝 (unitMass k f)) := by
  unfold unitMass
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall (fun n =>
      ((hcont n).pow 2).aestronglyMeasurable)
  · refine ⟨1, Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (fun x => ?_))⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh := hbound n x
    nlinarith
  · filter_upwards [ae_restrict_of_ae hae] with x hx
    exact hx.pow 2

/-- Almost everywhere, the inner coordinate integrals converge. -/
theorem ae_tendsto_coordSlice {m : ℕ} (i : Fin (m + 1))
    (g : ℕ → (Fin (m + 1) → ℝ) → ℝ) (f : (Fin (m + 1) → ℝ) → ℝ)
    (hcont : ∀ n, Continuous (g n)) (hbound : ∀ n x, 0 ≤ g n x ∧ g n x ≤ 1)
    (hae : ∀ᵐ x : Fin (m + 1) → ℝ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    ∀ᵐ x : Fin m → ℝ,
      Tendsto (fun n => coordSlice m i (g n) x) atTop (𝓝 (coordSlice m i f x)) := by
  have hprod := (measurePreserving_insert m i).quasiMeasurePreserving.ae hae
  have hfib := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [hfib] with x hx
  unfold coordSlice
  apply tendsto_integral_filter_of_norm_le_const
  · refine Filter.Eventually.of_forall (fun n => ?_)
    have hc : Continuous (fun t : ℝ => (i.insertNth t x : Fin (m + 1) → ℝ)) := by
      fun_prop
    exact ((hcont n).comp hc).aestronglyMeasurable
  · refine ⟨1, Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (fun t => ?_))⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound n _).1]
    exact (hbound n _).2
  · exact ae_restrict_of_ae hx

/-- Every squared coordinate-slice functional is continuous under the same
bounded almost-everywhere approximation. -/
theorem tendsto_unitSliceJ {m : ℕ} (i : Fin (m + 1))
    (g : ℕ → (Fin (m + 1) → ℝ) → ℝ) (f : (Fin (m + 1) → ℝ) → ℝ)
    (hcont : ∀ n, Continuous (g n)) (hbound : ∀ n x, 0 ≤ g n x ∧ g n x ≤ 1)
    (hae : ∀ᵐ x : Fin (m + 1) → ℝ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => unitSliceJ m (g n) i) atTop (𝓝 (unitSliceJ m f i)) := by
  have heq (h : (Fin (m + 1) → ℝ) → ℝ) :
      unitSliceJ m h i = ∫ x in cube m, coordSlice m i h x ^ 2 := by
    unfold unitSliceJ
    simp_rw [coordSlice_eq_interval]
  simp_rw [heq]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall (fun n =>
      ((measurable_coordSlice i (g n) (hcont n)).pow_const 2).aestronglyMeasurable)
  · refine ⟨1, Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (fun x => ?_))⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := coordSlice_norm_le_one i (g n) (hbound n) x
    rw [Real.norm_eq_abs, abs_le] at h
    nlinarith [h.1, h.2]
  · filter_upwards [ae_restrict_of_ae (ae_tendsto_coordSlice i g f hcont hbound hae)] with x hx
    exact hx.pow 2

#print axioms measurable_coordSlice
#print axioms tendsto_unitMass
#print axioms ae_tendsto_coordSlice
#print axioms tendsto_unitSliceJ

end Maynard.FunctionalContinuity
