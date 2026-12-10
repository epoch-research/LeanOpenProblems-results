import Submission.HNLocal.TraceMass

namespace HNLocal.Trace
open Set MeasureTheory Filter Metric Complex
open scoped ENNReal Topology

/-- Null exceptional angular pairs also have null *image*. This complementary direction
to `phaseSum_qmp` needs no inverse branches and no uniqueness convention. -/
theorem phaseSum_image_null (p : ℂ) {N : Set (ℝ × ℝ)} (hN : volume N = 0) :
    volume ((fun u : ℝ × ℝ => p + phase u.1 + phase u.2) '' N) = 0 := by
  let F (w : ℂ) := p + phase w.re + phase w.im
  have hφ : Differentiable ℝ phase := contDiff_phase.differentiable (by simp)
  have hD : Differentiable ℝ F := ((differentiable_const p).add (hφ.comp Complex.reCLM.differentiable)).add
    (hφ.comp Complex.imCLM.differentiable)
  have hz := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_null hN
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hD.differentiableOn hz)
  rintro _ ⟨⟨t,s⟩,htu,rfl⟩
  refine ⟨Complex.measurableEquivRealProd.symm (t,s),?_ ,rfl⟩
  simpa only [mem_preimage,MeasurableEquiv.apply_symm_apply] using htu

theorem ae_avoid_of_mass_zero {S : Set ℂ} (hS : MeasurableSet S) {x : ℂ} (hz : mass S x = 0) :
    ∀ᵐ s : ℝ, x + phase s ∉ S := by
  apply ae_of_ae_angular (fun t => by rw [phase_periodic t])
  simp only [ae_iff,not_not,angular_measure_eq hS,hz,mul_zero,ENNReal.ofReal_zero]

/-- At almost every actual sum pose, labels at the sum point avoid both nominal lists. -/
theorem pair_avoid {C : Ink → Set ℂ} (hm : ∀ i, MeasurableSet (C i)) (p : ℂ) :
    ∀ᵐ u : ℝ × ℝ, ∀ i, p + phase u.1 + phase u.2 ∈ C i → i ∉ lists C p u.1 ∧ i ∉ lists C p u.2 := by
  have h (i : Ink) : ∀ᵐ u : ℝ × ℝ, p + phase u.1 + phase u.2 ∈ C i → i ∉ lists C p u.1 := by
    apply (Measure.ae_prod_iff_ae_ae _).2
    · apply ae_of_all; intro t
      by_cases hz : i ∈ lists C p t
      · exact (ae_avoid_of_mass_zero (hm i) (mem_lists.1 hz)).mono fun s hs hbad => (hs hbad).elim
      · exact ae_of_all _ (fun _ _ => hz)
    · simp only [← not_and]
      exact (((hm i).preimage (by fun_prop : Measurable (fun u : ℝ × ℝ => p + phase u.1 + phase u.2))).inter
        ((measurableSet_mem_lists hm p i).preimage measurable_fst)).compl
  apply ae_all_iff.2; intro i
  filter_upwards [h i, Measure.measurePreserving_swap.quasiMeasurePreserving.ae (h i)] with u hu hv hi
  exact ⟨hu hi,hv (by simpa only [Prod.swap,add_right_comm p] using hi)⟩

/-- A prescribed root, a planar conull set of endpoints, **every** inverse pair for each endpoint. -/
theorem sum_avoid {C : Ink → Set ℂ} (hm : ∀ i, MeasurableSet (C i)) (p : ℂ) :
    ∀ᵐ z : ℂ, ∀ t s : ℝ, p + phase t + phase s = z → ∀ i, z ∈ C i →
      i ∉ lists C p t ∧ i ∉ lists C p s := by
  have hn := phaseSum_image_null p (ae_iff.mp (pair_avoid hm p))
  filter_upwards [compl_mem_ae_iff.mpr hn]
    with z hz t s he i hi
  by_contra hbad
  apply hz
  exact ⟨(t,s),fun h => hbad (h i (he ▸ hi)),he⟩

end HNLocal.Trace
