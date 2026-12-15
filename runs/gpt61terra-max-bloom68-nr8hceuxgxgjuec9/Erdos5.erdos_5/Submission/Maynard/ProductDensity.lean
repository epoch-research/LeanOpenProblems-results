import Submission.Maynard.ProfileMeasure

/-!
# Products of absolutely continuous measures

A finite product of measures with the same nonnegative integrable real
density is the product-base measure with the product density.  This supplies
the exact bridge from the verified product-probability estimate to the
Lebesgue integrals of the explicit Maynard test profile.
-/

open Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.ProductDensity

open Maynard.VariationalStep Maynard.ProfileMeasure

/-- Finite product of nonnegative, integrable densities.  The identity is
proved from uniqueness of finite product measures and Fubini on measurable
rectangles. -/
theorem pi_withDensity_ofReal {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (f : Ω → ℝ) (hf : Measurable f)
    (hfi : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
    Measure.pi (fun _ : ι => μ.withDensity (fun x => ENNReal.ofReal (f x))) =
      (Measure.pi (fun _ : ι => μ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : ι, f (x i))) := by
  classical
  let ν : Measure Ω := μ.withDensity (fun x => ENNReal.ofReal (f x))
  have hνfinite : IsFiniteMeasure ν := by
    apply isFiniteMeasure_withDensity
    apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hf0)).2
    exact hfi
  letI : IsFiniteMeasure ν := hνfinite
  change Measure.pi (fun _ : ι => ν) = _
  apply Measure.pi_eq
  intro s hs
  have hmeas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hmeas, Measure.restrict_pi_pi]
  have hfis (i : ι) : Integrable f (μ.restrict (s i)) := hfi.integrableOn
  have hprod : Integrable (fun x : ι → Ω => ∏ i, f (x i))
      (Measure.pi (fun i => μ.restrict (s i))) :=
    Integrable.fintype_prod (fun i => hfis i)
  have hprod0 : ∀ x : ι → Ω, 0 ≤ ∏ i, f (x i) := by
    intro x
    exact Finset.prod_nonneg (fun i hi => hf0 (x i))
  rw [← ofReal_integral_eq_lintegral_ofReal hprod (Filter.Eventually.of_forall hprod0)]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : ι) => f)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i hi => integral_nonneg hf0)]
  apply Finset.prod_congr rfl
  intro i hi
  change ENNReal.ofReal (∫ x, f x ∂μ.restrict (s i)) =
    (μ.withDensity fun x => ENNReal.ofReal (f x)) (s i)
  rw [withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hfis i) (Filter.Eventually.of_forall hf0)

/-- Exact conversion between the product law and the product `g²` Lebesgue
integral on every measurable set. -/
theorem product_law_real_eq (m : ℕ) (A : Set (Fin m → ℝ)) (hA : MeasurableSet A) :
    (Measure.pi (fun _ : Fin m => law)).real A =
      (320 / 127 : ℝ) ^ m *
        ∫ x in A, ∏ i : Fin m, g (x i) ^ 2 := by
  let f : ℝ → ℝ := fun t => (320 / 127 : ℝ) * g t ^ 2
  have hf : Measurable f := measurable_const.mul (measurable_g.pow_const 2)
  have hfi : Integrable f := integrable_g_sq.const_mul (320 / 127 : ℝ)
  have hf0 : ∀ t, 0 ≤ f t := density_nonneg
  have hproduct := pi_withDensity_ofReal (ι := Fin m) (volume : Measure ℝ) f hf hfi hf0
  have hprodInt : Integrable (fun x : Fin m → ℝ => ∏ i, f (x i)) :=
    Integrable.fintype_prod (fun _ : Fin m => hfi)
  have hprod0 : ∀ x : Fin m → ℝ, 0 ≤ ∏ i, f (x i) := by
    intro x
    exact Finset.prod_nonneg (fun i hi => hf0 (x i))
  have hprodmeas : Measurable (fun x : Fin m → ℝ => ∏ i, f (x i)) := by
    apply Finset.measurable_prod
    intro i hi
    exact hf.comp (measurable_pi_apply i)
  have hreal : (Measure.pi (fun _ : Fin m => law)).real A =
      ∫ x in A, ∏ i, f (x i) := by
    rw [measureReal_def]
    have he : Measure.pi (fun _ : Fin m => law) =
        (volume : Measure (Fin m → ℝ)).withDensity
          (fun x => ENNReal.ofReal (∏ i, f (x i))) := by
      change Measure.pi (fun _ : Fin m =>
        (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (f t))) =
          (volume : Measure (Fin m → ℝ)).withDensity
            (fun x => ENNReal.ofReal (∏ i, f (x i)))
      rw [MeasureTheory.volume_pi]
      exact hproduct
    rw [he, withDensity_apply _ hA]
    rw [← ofReal_integral_eq_lintegral_ofReal hprodInt.integrableOn
      (Filter.Eventually.of_forall hprod0)]
    rw [ENNReal.toReal_ofReal (integral_nonneg hprod0)]
  rw [hreal]
  have hfactor (x : Fin m → ℝ) : (∏ i, f (x i)) =
      (320 / 127 : ℝ) ^ m * ∏ i, g (x i) ^ 2 := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hfactor]
  rw [integral_const_mul]

#print axioms pi_withDensity_ofReal
#print axioms product_law_real_eq

end Maynard.ProductDensity
