import Submission.HNSix.LeafKernel

/-! Independent circle leaves and the (planar) absolute continuity of their differences.
We use the whole two-angle map: parallel tangent pairs form a null set. Thus there is no
need to coordinate the choice of subarcs for different pairs of labels. -/
noncomputable section
namespace HNSix.LeafArc
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal Real

/-- A unit leaf, parametrized by ordinary angle; interval length is arclength. -/
def dir (a : ℝ) : ℂ := ⟨Real.cos a, Real.sin a⟩

@[fun_prop] theorem continuous_dir : Continuous dir :=
  Complex.equivRealProdCLM.symm.continuous.comp (Real.continuous_cos.prodMk Real.continuous_sin)

@[simp] theorem norm_dir (a : ℝ) : ‖dir a‖ = 1 := by
  simp [dir, Complex.norm_def, Complex.normSq_apply, ← sq, Real.cos_sq_add_sin_sq]

theorem dir_arg {z : ℂ} (hz : ‖z‖ = 1) : dir z.arg = z := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  apply Complex.ext <;> simp [dir, Complex.cos_arg hn, Complex.sin_arg, hz]

private def chord (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos q.2 - Real.cos q.1, Real.sin q.2 - Real.sin q.1)

private def chordD (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.sin q.1, -Real.sin q.2; -Real.cos q.1, Real.cos q.2]).toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
private theorem hasDeriv_chord (q : ℝ × ℝ) : HasFDerivAt chord (chordD q) q := by
  unfold chordD
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hf := @hasFDerivAt_fst ℝ _ ℝ _ _ ℝ _ _ q
  have hg := @hasFDerivAt_snd ℝ _ ℝ _ _ ℝ _ _ q
  have h := HasFDerivAt.prodMk (𝕜 := ℝ)
    (((Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hg).sub
      ((Real.hasDerivAt_cos q.1).comp_hasFDerivAt q hf))
    (((Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hg).sub
      ((Real.hasDerivAt_sin q.1).comp_hasFDerivAt q hf))
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext <;> simp <;> ring

private theorem det_chordD (q : ℝ × ℝ) : (chordD q).det = Real.sin (q.1-q.2) := by
  simp only [chordD, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, Real.sin_sub]; ring

/-- A strict derivative with a nonzero determinant gives a local lower area bound.
This null-set consequence applies to arbitrary subsets of the neighborhood. -/
private theorem local_null {f : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (h : HasStrictFDerivAt f A x) (hd : A.det ≠ 0) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, volume (f '' S) = 0 → volume S = 0 := by
  have hp : 0 < |A.det| := abs_pos.mpr hd
  let m : ℝ≥0 := ⟨|A.det|/2, (half_pos hp).le⟩
  have hm : (m : ℝ≥0∞) < ENNReal.ofReal |A.det| := by
    apply ENNReal.coe_lt_coe.mpr
    change (m : ℝ) < (Real.toNNReal |A.det| : ℝ)
    rw [Real.toNNReal_of_nonneg hp.le]
    exact half_lt_self hp
  obtain ⟨δ, hδ, hδp⟩ := ((mul_le_addHaar_image_of_lt_det volume A hm).and self_mem_nhdsWithin).exists
  obtain ⟨U,hU,hf⟩ := h.approximates_deriv_on_nhds (Or.inr hδp)
  refine ⟨U,hU,fun S hS hz => ?_⟩
  have h' := hδ S f (hf.mono_set hS)
  rw [hz, nonpos_iff_eq_zero, mul_eq_zero] at h'
  exact h'.resolve_left (by exact_mod_cast (show m ≠ 0 from ne_of_gt (show 0 < m from half_pos hp)))

private theorem ae_regular : ∀ᵐ q : ℝ × ℝ, Real.sin (q.1-q.2) ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae (by exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet)).2
  refine ae_of_all _ fun x => ?_
  filter_upwards [(countable_range (fun n : ℤ => x - n * Real.pi)).ae_notMem (volume : Measure ℝ)] with y hy
  intro hz
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hz
  exact hy ⟨n,by linarith⟩

private theorem chord_quasi : Measure.QuasiMeasurePreserving chord volume volume := by
  have hc : ContDiff ℝ 1 chord := by unfold chord; fun_prop
  refine ⟨hc.continuous.measurable, Measure.AbsolutelyContinuous.mk (fun N hN h0 => ?_)⟩
  rw [Measure.map_apply hc.continuous.measurable hN]
  let S := chord ⁻¹' N ∩ {q | Real.sin (q.1-q.2) ≠ 0}
  suffices hz : volume S = 0 by
    have he : S =ᵐ[volume] chord ⁻¹' N := by
      filter_upwards [ae_regular] with q hq
      exact propext ⟨fun h => h.1, fun h => ⟨h,hq⟩⟩
    rwa [measure_congr he] at hz
  apply measure_null_of_locally_null S
  intro q hq
  obtain ⟨U,hU,hnull⟩ := local_null (hc.contDiffAt.hasStrictFDerivAt' (hasDeriv_chord q) one_ne_zero)
    (det_chordD q ▸ hq.2)
  exact ⟨U ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
    hnull _ inter_subset_left (measure_mono_null (image_subset_iff.mpr (inter_subset_right.trans inter_subset_left)) h0)⟩

/-- The angle-pair chord map pulls planar null sets back to product-null sets. -/
theorem quasiMeasurePreserving_dir_sub : Measure.QuasiMeasurePreserving
    (fun q : ℝ × ℝ => dir q.2 - dir q.1) volume volume :=
  Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp chord_quasi

end HNSix.LeafArc
