import Submission.Maynard.SmoothSimplex

/-!
# Convergence of the smooth simplex integrals

The smooth approximants converge almost everywhere to the finite-step test.
This module proves convergence of both the mass and every squared coordinate
slice by dominated convergence, including the Fubini step needed for
almost-everywhere convergence inside slices.  The coordinate integrals are
the exact unit-cube functionals used in the variational certificate.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.SmoothIntegration

open Maynard.VariationalStep Maynard.SimplexTest Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.SmoothProfile Maynard.SmoothSimplex

/-- The unit cube is compact in every finite dimension. -/
theorem compact_cube (k : ℕ) : IsCompact (cube k) :=
  isCompact_univ_pi (fun _ : Fin k => isCompact_Icc)

/-- Lebesgue measure restricted to the unit cube is finite. -/
noncomputable instance cube_finite (k : ℕ) :
    IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict (cube k)) :=
  isFiniteMeasure_restrict.mpr (compact_cube k).measure_ne_top

/-- Lebesgue measure restricted to the unit interval is finite. -/
noncomputable instance interval_finite :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
  isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])

/-- Inserting a coordinate is measure preserving from the product with the
coordinate placed second. -/
theorem measurePreserving_insert (m : ℕ) (i : Fin (m + 1)) :
    MeasurePreserving (fun z : (Fin m → ℝ) × ℝ => i.insertNth z.2 z.1)
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
      (volume : Measure (Fin (m + 1) → ℝ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hi := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm e
  have hs := (Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))))
  have h := hi.comp hs
  have heq : (fun z : (Fin m → ℝ) × ℝ => i.insertNth z.2 z.1) =
      (fun z => e.symm (Prod.swap z)) := by
    funext z j
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  rw [heq]
  exact h

/-- For almost every outer coordinate vector, almost every inserted value
avoids all the original step and simplex boundaries. -/
theorem ae_ae_regular_insert (m : ℕ) (i : Fin (m + 1)) :
    ∀ᵐ x : Fin m → ℝ, ∀ᵐ t : ℝ, Regular (m + 1) (i.insertNth t x) := by
  have h := (measurePreserving_insert m i).quasiMeasurePreserving.ae
    (ae_regular (k := m + 1) (by omega))
  exact Measure.ae_ae_of_ae_prod h

/-- The integral in one coordinate, taken over the unit interval. -/
noncomputable def coordSlice (m : ℕ) (i : Fin (m + 1))
    (f : (Fin (m + 1) → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  ∫ t in Set.Ioc (0 : ℝ) 1, f (i.insertNth t x)

theorem coordSlice_eq_interval (m : ℕ) (i : Fin (m + 1))
    (f : (Fin (m + 1) → ℝ) → ℝ) (x : Fin m → ℝ) :
    coordSlice m i f x = ∫ t : ℝ in (0 : ℝ)..1, f (i.insertNth t x) := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  rfl

/-- A smooth coordinate integral is measurable in its remaining variables. -/
theorem measurable_coordSlice_smooth (n m : ℕ) (i : Fin (m + 1)) :
    Measurable (coordSlice m i (smoothF n (m + 1))) := by
  have hc : Continuous (fun z : (Fin m → ℝ) × ℝ =>
      (i.insertNth z.2 z.1 : Fin (m + 1) → ℝ)) := by
    fun_prop
  have hf : Measurable (fun z : (Fin m → ℝ) × ℝ =>
      smoothF n (m + 1) (i.insertNth z.2 z.1)) :=
    ((smoothF_contDiff n (m + 1) 0).continuous.comp hc).measurable
  have h := (hf.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Set.Ioc 0 1))).measurable
  exact h

/-- All smooth coordinate slices have absolute value at most one. -/
theorem coordSlice_smooth_norm_le_one (n m : ℕ) (i : Fin (m + 1))
    (x : Fin m → ℝ) : ‖coordSlice m i (smoothF n (m + 1)) x‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1))
    (f := fun t : ℝ => smoothF n (m + 1) (i.insertNth t x)) (C := (1 : ℝ))
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothF_bounds n (m + 1) _).1]
      exact smoothF_le_one n (m + 1) _)
  have hmeasure : ((volume : Measure ℝ).restrict (Set.Ioc 0 1)).real Set.univ = 1 := by
    simp [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
  simpa only [coordSlice, hmeasure, mul_one] using h

/-- The finite-step mass is the limit of the smooth masses. -/
theorem tendsto_unitMass_smooth {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => unitMass k (smoothF n k)) atTop (𝓝 (unitMass k (F k))) := by
  unfold unitMass
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall (fun n =>
      ((smoothF_contDiff n k 0).continuous.pow 2).aestronglyMeasurable)
  · refine ⟨1, Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (fun x => ?_))⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [(smoothF_bounds n k x).1, smoothF_le_one n k x]
  · filter_upwards [ae_restrict_of_ae (ae_tendsto_smoothF hk)] with x hx
    exact hx.pow 2

/-- In almost every outer fiber, dominated convergence applies to the inner
coordinate integral. -/
theorem ae_tendsto_coordSlice_smooth (m : ℕ) (i : Fin (m + 1)) :
    ∀ᵐ x : Fin m → ℝ,
      Tendsto (fun n : ℕ => coordSlice m i (smoothF n (m + 1)) x)
        atTop (𝓝 (coordSlice m i (F (m + 1)) x)) := by
  filter_upwards [ae_ae_regular_insert m i] with x hx
  unfold coordSlice
  apply tendsto_integral_filter_of_norm_le_const
  · refine Filter.Eventually.of_forall (fun n => ?_)
    have hc : Continuous (fun t : ℝ => (i.insertNth t x : Fin (m + 1) → ℝ)) := by
      fun_prop
    exact ((smoothF_contDiff n (m + 1) 0).continuous.comp hc).aestronglyMeasurable
  · refine ⟨1, Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (fun t => ?_))⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothF_bounds n (m + 1) _).1]
    exact smoothF_le_one n (m + 1) _
  · filter_upwards [ae_restrict_of_ae hx] with t ht
    have heq : (fun n : ℕ => smoothF n (m + 1) (i.insertNth t x)) =ᶠ[atTop]
        (fun _ => F (m + 1) (i.insertNth t x)) :=
      eventually_smoothF_eq_F (by omega) ht
    exact Tendsto.congr' heq.symm tendsto_const_nhds

/-- Every squared coordinate-slice functional converges to the one for the
step test. -/
theorem tendsto_unitSliceJ_smooth (m : ℕ) (i : Fin (m + 1)) :
    Tendsto (fun n : ℕ => unitSliceJ m (smoothF n (m + 1)) i)
      atTop (𝓝 (unitSliceJ m (F (m + 1)) i)) := by
  have heq (f : (Fin (m + 1) → ℝ) → ℝ) :
      unitSliceJ m f i = ∫ x in cube m, coordSlice m i f x ^ 2 := by
    unfold unitSliceJ
    simp_rw [coordSlice_eq_interval]
  simp_rw [heq]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall (fun n =>
      ((measurable_coordSlice_smooth n m i).pow_const 2).aestronglyMeasurable)
  · refine ⟨1, Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (fun x => ?_))⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := coordSlice_smooth_norm_le_one n m i x
    rw [Real.norm_eq_abs, abs_le] at h
    nlinarith [h.1, h.2]
  · filter_upwards [ae_restrict_of_ae (ae_tendsto_coordSlice_smooth m i)] with x hx
    exact hx.pow 2

#print axioms measurePreserving_insert
#print axioms ae_ae_regular_insert
#print axioms measurable_coordSlice_smooth
#print axioms coordSlice_smooth_norm_le_one
#print axioms tendsto_unitMass_smooth
#print axioms ae_tendsto_coordSlice_smooth
#print axioms tendsto_unitSliceJ_smooth

end Maynard.SmoothIntegration
