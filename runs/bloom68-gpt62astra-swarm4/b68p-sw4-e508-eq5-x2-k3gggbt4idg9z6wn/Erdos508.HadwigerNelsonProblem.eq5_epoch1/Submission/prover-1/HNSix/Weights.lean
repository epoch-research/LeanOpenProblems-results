import Submission.HNSix.WeightsProjection

/-! Continuous simplex weights for any translation- and rotation-invariant
probability on proper colorings. No regularity of the individual colorings
or joint measurability of the plane action is used. -/
noncomputable section
namespace HNSix
open MeasureTheory Weights

/-- Project the origin indicators to continuous translation vectors and take
their orbits. Unit-distance orthogonality survives this projection. -/
theorem weightField_of_invariant (μ : Measure ProperColoring) [IsProbabilityMeasure μ]
    (ht : ∀ a : ℂ, MeasurePreserving (ProperColoring.translate a) μ μ)
    (hr : ∀ (u : ℂ) (hu : ‖u‖ = 1), MeasurePreserving (ProperColoring.rotate u hu) μ μ) :
    Nonempty (WeightField μ) := by
  let π := rep ht
  let W (i : Hue) (z : ℂ) := π.U z (project π (colorVec i))
  refine ⟨{ W := W, cont := fun i => project_cont π (colorVec i), pos := ?_,
            sum_one := ?_, orth := ?_ }⟩
  · intro i z
    apply translate_nonneg ht z (project_nonneg ht (colorVec i) ?_)
    filter_upwards [colorVec_ae (μ := μ) i] with ω h
    rw [h]; split <;> norm_num
  · intro z
    have h := Lp.coeFn_fun_finsetSum Finset.univ (fun i => W i z)
    rw [show (∑ i, W i z) = Lp.const 2 μ (1 : ℝ) from sum_project_translate ht z] at h
    exact h.symm.trans (Lp.coeFn_const 2 μ (1 : ℝ))
  · intro i x y hxy
    have hne : y ≠ x := fun h => by simp [h] at hxy
    exact (project_inner_orbits π (colorVec i) x y hne (color_sing_radial ht hr i)).trans
      (colorVec_orth ht i x y hxy)

end HNSix
