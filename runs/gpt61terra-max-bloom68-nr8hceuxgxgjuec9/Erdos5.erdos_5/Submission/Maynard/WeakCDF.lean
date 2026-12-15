import Submission.Maynard.WheelEmpirical

/-!
# From cumulative distribution convergence to weak convergence

Pointwise convergence of real cumulative distribution functions of
probability measures implies weak convergence.  The proof applies the
portmanteau π-system criterion to finite half-open intervals.  This
criterion is then specialized to the explicit growing-wheel logarithmic
empirical probability measures.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace Maynard.WeakCDF

open Maynard.WheelEmpirical Maynard.GrowingWheel GPY.Bridge

/-- Pointwise convergence of real CDFs implies weak convergence for a
countably generated filter.  No continuity assumption on the limiting CDF
is needed because convergence is assumed at every real point. -/
theorem tendsto_probability_of_real_cdf {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hcdf : ∀ t : ℝ, Tendsto (fun i => ((μ i : ProbabilityMeasure ℝ) : Measure ℝ).real (Iic t))
      l (𝓝 (((ν : ProbabilityMeasure ℝ) : Measure ℝ).real (Iic t)))) :
    Tendsto μ l (𝓝 ν) := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, a < b ∧ Ioc a b = s}
  have hS : IsPiSystem S := by
    simpa only [S, id_eq] using isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)
  apply hS.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro s ⟨a, b, hab, rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hxu
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu x hxu
    refine ⟨Ioc (x - ε / 2) (x + ε / 2), ⟨x - ε / 2, x + ε / 2, by linarith, rfl⟩,
      Ioc_mem_nhds (by linarith) (by linarith), ?_⟩
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    simp only [Set.mem_Ioc] at hy
    constructor <;> linarith
  · rintro s ⟨a, b, hab, rfl⟩
    have hdiff (P : ProbabilityMeasure ℝ) : (P : Measure ℝ).real (Ioc a b) =
        (P : Measure ℝ).real (Iic b) - (P : Measure ℝ).real (Iic a) := by
      rw [← Set.Iic_sdiff_Iic]
      exact measureReal_diff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic
    apply (NNReal.tendsto_coe).mp
    change Tendsto (fun i => ((μ i : ProbabilityMeasure ℝ) : Measure ℝ).real (Ioc a b))
      l (𝓝 (((ν : ProbabilityMeasure ℝ) : Measure ℝ).real (Ioc a b)))
    simp_rw [hdiff]
    exact (hcdf b).sub (hcdf a)

/-- The explicit wheel divisor-log probability measures converge weakly to
uniform measure on `[0,1]`. -/
theorem tendsto_wheelEmpirical (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => wheelEmpirical (wheel X) (level δ X)) atTop (𝓝 uniform01) :=
  tendsto_probability_of_real_cdf _ _ (tendsto_wheelEmpirical_cdf_real δ hδ)

/-- Every bounded continuous one-dimensional test therefore has the
expected uniform limit. -/
theorem tendsto_wheelEmpirical_integral (δ : ℝ) (hδ : δ < 1 / 4)
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun X : ℕ => ∫ z, f z ∂(wheelEmpirical (wheel X) (level δ X) : Measure ℝ))
      atTop (𝓝 (∫ z, f z ∂(uniform01 : Measure ℝ))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_wheelEmpirical δ hδ)) f

#print axioms tendsto_probability_of_real_cdf
#print axioms tendsto_wheelEmpirical
#print axioms tendsto_wheelEmpirical_integral

end Maynard.WeakCDF
