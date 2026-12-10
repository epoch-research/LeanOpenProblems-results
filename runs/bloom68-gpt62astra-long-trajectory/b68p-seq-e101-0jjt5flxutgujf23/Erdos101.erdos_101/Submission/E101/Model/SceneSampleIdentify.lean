import Submission.E101.Model.SceneSampleWindow

/-! # Two uniqueness tools for the crossing experiment -/
namespace E101.Model
open Stationary Scenery MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal BoundedContinuousFunction
noncomputable section

/-- Nonnegative, locally integrable tests can be identified on the entire
plane; it suffices to compare their integrals on the rational windows. -/
theorem ae_eq_of_window_tests {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ q, 0 ≤ f q) (hg' : ∀ q, 0 ≤ g q) (hi : ∀ W : Window, IntegrableOn f W.region)
    (hj : ∀ W : Window, IntegrableOn g W.region) (h : ∀ W : Window, ∫ q in W.region, f q = ∫ q in W.region, g q) : f =ᵐ[volume] g := by
  have eq : (volume : Measure Plane).withDensity (fun q => ENNReal.ofReal (f q)) = volume.withDensity (fun q => ENNReal.ofReal (g q)) := by
    apply ext_windows
    · intro W; rw [withDensity_apply _ (show MeasurableSet W.region from measurableSet_rect ..),
        ← ofReal_integral_eq_lintegral_ofReal (hi W) (ae_of_all _ hf')]; exact ENNReal.ofReal_lt_top
    · intro W; rw [withDensity_apply _ (show MeasurableSet W.region from measurableSet_rect ..),
        withDensity_apply _ (show MeasurableSet W.region from measurableSet_rect ..),
        ← ofReal_integral_eq_lintegral_ofReal (hi W) (ae_of_all _ hf'),← ofReal_integral_eq_lintegral_ofReal (hj W) (ae_of_all _ hg'),h]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hf.ennreal_ofReal.aemeasurable hg.ennreal_ofReal.aemeasurable).mp eq] with q hq
  simpa only [ENNReal.toReal_ofReal (hf' q),ENNReal.toReal_ofReal (hg' q)] using congrArg ENNReal.toReal hq

/-- A countable nonnegative bounded continuous determining list for finite
measures, including zero. The space itself need not be compact. -/
theorem exists_crossing_tests (Y : Type*) [MeasurableSpace Y] [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] :
    ∃ d : Option ℕ → Y →ᵇ ℝ, (∀ k y, 0 ≤ d k y) ∧ ∀ (m n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n],
      (∀ k, ∫ y, d k y ∂m = ∫ y, d k y ∂n) → m = n := by
  classical
  let := metrizableSpaceMetric Y
  let B := ℕ → unitInterval
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
  let a (j : ℕ) := (BoundedContinuousFunction.mkOfCompact (denseSeq C(B,ℝ) j)).compContinuous (⟨e,he.continuous⟩ : C(Y,B))
  let d : Option ℕ → Y →ᵇ ℝ := fun k => k.elim (BoundedContinuousFunction.const Y 1) (fun j => a j + BoundedContinuousFunction.const Y ‖a j‖)
  refine ⟨d,?_,?_⟩
  · rintro (_ | j) y
    · exact zero_le_one
    · change 0 ≤ a j y + ‖a j‖; linarith [neg_abs_le (a j y),(a j).norm_coe_le_norm y, Real.norm_eq_abs (a j y)]
  · intro m n _ _ H
    rcases isEmpty_or_nonempty Y with _ | _
    · exact Subsingleton.elim ..
    let p : FiniteMeasure Y := ⟨m,inferInstance⟩; let t : FiniteMeasure Y := ⟨n,inferInstance⟩
    have mass : m.real univ = n.real univ := by simpa [d,integral_const,smul_eq_mul] using H none
    have hm : p.mass = t.mass := NNReal.eq mass
    have ht := weak_of_embed_dense e he (fun _ => p) t (hm ▸ tendsto_const_nhds) fun j => by
      have h := H (some j)
      change (∫ y, a j y + ‖a j‖ ∂m) = ∫ y, a j y + ‖a j‖ ∂n at h
      rw [integral_add ((a j).integrable _) (integrable_const _),integral_add ((a j).integrable _) (integrable_const _),integral_const,integral_const,mass] at h
      have heq := add_right_cancel h
      exact (show Tendsto (fun _ : ℕ => ∫ y, a j y ∂m) atTop (𝓝 (∫ y, a j y ∂n)) from heq ▸ tendsto_const_nhds)
    exact congrArg FiniteMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds ht)

end
end E101.Model
