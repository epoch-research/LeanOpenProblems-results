import Mathlib

/-! # Weak limits of bounded translates and vanishing on the discontinuous complement -/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace HN
variable {𝕜 E α : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A bounded family of Hilbert vectors has a weak limit along every ultrafilter.
Does not assume separability or that the parameter filter is sequential. -/
theorem exists_inner_ultralimit [CompleteSpace E] (l : Ultrafilter α) (a : α → E)
    (B : ℝ) (hB : ∀ᶠ n in (l : Filter α), ‖a n‖ ≤ B) :
    ∃ z : E, ∀ w : E, Tendsto (fun n => inner 𝕜 (a n) w) l (𝓝 (inner 𝕜 z w)) := by
  let F : α → WeakDual 𝕜 E := fun n => StrongDual.toWeakDual ((InnerProductSpace.toDual 𝕜 E) (a n))
  let K := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) B
  have hK : K ∈ l.map F := by
    change ∀ᶠ n in (l : Filter α), dist ((InnerProductSpace.toDual 𝕜 E) (a n)) 0 ≤ B
    simpa only [dist_zero_right, LinearIsometryEquiv.norm_map] using hB
  obtain ⟨L, -, hL⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) B).ultrafilter_le_nhds' (l.map F) hK
  refine ⟨(InnerProductSpace.toDual 𝕜 E).symm L.toStrongDual, fun w => ?_⟩
  have hL' : Tendsto F l (𝓝 L) := hL
  rw [InnerProductSpace.toDual_symm_apply]
  have h' := ((WeakDual.eval_continuous w).tendsto L).comp hL'
  exact h' 

/-- Vanishing criterion for the linear case of averaging over fine rational grids.
A bounded family with small rational-shift increments pairs negligibly with every vector
orthogonal to the continuous-line vectors. -/
theorem tendsto_inner_zero_of_line_variation [CompleteSpace E] (l : Filter α) (a : α → E)
    (T : ℚ → (E ≃ₗᵢ[𝕜] E)) (hT0 : ∀z, T 0 z = z)
    (C B : ℝ) (hC : 0 ≤ C)
    (hB : ∀ᶠ n in l, ‖a n‖ ≤ B)
    (hvar : ∀ q : ℚ, ∀ᶠ n in l, ‖T q (a n) - a n‖ ≤ C * ‖q‖)
    (w : E) (hw : ∀ z : E, ContinuousAt (fun q : ℚ => T q z) 0 → inner 𝕜 z w = 0) :
    Tendsto (fun n => inner 𝕜 (a n) w) l (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun u hu => ?_
  obtain ⟨z, hz⟩ := exists_inner_ultralimit (𝕜 := 𝕜) u a B (hB.filter_mono hu)
  have hzvar (q : ℚ) : ‖T q z - z‖ ≤ C * ‖q‖ := by
    let v := T q z - z
    have h : Tendsto (fun n => inner 𝕜 (T q (a n) - a n) v) u (𝓝 (inner 𝕜 v v)) := by
      simp only [v, inner_sub_left, LinearIsometryEquiv.inner_map_eq_flip]
      exact (hz _).sub (hz _)
    have H : ‖inner 𝕜 v v‖ ≤ (C * ‖q‖) * ‖v‖ := by
      apply le_of_tendsto h.norm
      filter_upwards [(hvar q).filter_mono hu] with n hn
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    rw [inner_self_eq_norm_sq_to_K, sq, norm_mul, RCLike.norm_ofReal, abs_norm] at H
    by_cases hv : v = 0
    · change ‖v‖ ≤ _; simp [hv, mul_nonneg hC]
    · exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp H
  have hzw := hw z (by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/(C+1), div_pos hε (by positivity), fun q hq => ?_⟩
    rw [hT0, dist_eq_norm]
    rw [dist_zero_right] at hq
    calc ‖T q z-z‖ ≤ C*‖q‖ := hzvar q
         _ ≤ (C+1)*‖q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
         _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hq)
  simpa [hzw] using hz w

end HN
#print axioms HN.tendsto_inner_zero_of_line_variation
