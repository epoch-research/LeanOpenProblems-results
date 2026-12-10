import Submission.HNLocal.Basic

namespace HNLocal.Trace
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E × ℝ → ℝ} {z : E} {a b : ℝ}

private lemma slice_deriv {q : E × ℝ} (h : DifferentiableAt ℝ F q) :
    HasDerivAt (fun t => F (q.1,t)) (fderiv ℝ F q (0,1)) q.2 :=
  h.hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))

/-- Uniformly noncollapsing changes of angular variable near a regular nominal slice.
Controls any measurable shrinking error set by the size of its image. -/
theorem pull_distortion
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (z,t))
    (hd : ∀ t ∈ Icc a b, HasDerivAt (fun s => F (z,s)) 1 t) :
    ∀ᶠ u in 𝓝 z, ContinuousOn (fun t => F (u,t)) (Icc a b) ∧
      ∀ S ⊆ Icc a b, MeasurableSet S → volume S ≤ 2 * volume ((fun t => F (u,t)) '' S) := by
  let D (q : E × ℝ) := fderiv ℝ F q (0,1)
  have H : ∀ᶠ u in 𝓝 z, ∀ t ∈ Icc a b, DifferentiableAt ℝ F (u,t) ∧ (1:ℝ)/2 < D (u,t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc' := hc t ht
    have h1 := slice_deriv hc'.differentiableAt_one
    have hD : D (z,t) = 1 := h1.unique (hd t ht)
    have hcont : ContinuousAt D (z,t) := (hc'.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    filter_upwards [hc'.eventually (by decide), hcont.eventually (lt_mem_nhds (show (1:ℝ)/2 < D (z,t) by rw [hD]; norm_num))]
      with q hq hq'; exact ⟨hq.differentiableAt_one, hq'⟩
  filter_upwards [H] with u hu
  let f (t : ℝ) := F (u,t)
  have hder t (ht : t ∈ Icc a b) : HasDerivAt f (D (u,t)) t := slice_deriv (hu t ht).1
  have hcont : ContinuousOn f (Icc a b) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) hcont
    intro t ht; have hs := interior_subset ht
    rw [(hder t hs).deriv]; exact (by norm_num : 0 < (1:ℝ)/2).trans (hu t hs).2
  refine ⟨hcont,fun S hs hS => ?_⟩
  have he := lintegral_deriv_eq_volume_image_of_monotoneOn hS
    (fun t ht => (hder t (hs ht)).hasDerivWithinAt) (hmono.monotoneOn.mono hs)
  have hle : ENNReal.ofReal ((1:ℝ)/2) * volume S ≤ volume (f '' S) := by
    rw [← he, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with t ht
    exact ENNReal.ofReal_le_ofReal (hu t (hs ht)).2.le
  calc volume S = 2 * (ENNReal.ofReal ((1:ℝ)/2) * volume S) := by
                      rw [← mul_assoc, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num [ENNReal.mul_inv_cancel]
       _ ≤ 2 * volume (f '' S) := by gcongr

/-- Compact-set pullback stability in measure for near-identity smooth slices on an interval. -/
theorem pull_compact
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (z,t))
    (hd : ∀ t ∈ Icc a b, HasDerivAt (fun s => F (z,s)) 1 t)
    {K : Set ℝ} (hK : IsCompact K) (hI : K ⊆ Icc a b) (hfix : ∀ t ∈ K, F (z,t) = t) :
    Tendsto (fun u => volume (K \ ((fun t => F (u,t)) ⁻¹' K))) (𝓝 z) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨U,hKU,hU,_,hsmall⟩ := hK.isClosed.measurableSet.exists_isOpen_sdiff_lt
    (μ := volume) hK.measure_ne_top (show ε/2 ≠ 0 from (ENNReal.div_pos hε.ne' (by norm_num)).ne')
  have hu : ∀ᶠ u in 𝓝 z, ∀ t ∈ K, F (u,t) ∈ U := by
    apply hK.eventually_forall_of_forall_eventually
    intro t ht
    exact (hc t (hI ht)).continuousAt (hU.mem_nhds (by rw [hfix t ht]; exact hKU ht))
  filter_upwards [pull_distortion hc hd, hu] with u ⟨hcont,hvol⟩ hm
  let f (t : ℝ) := F (u,t)
  have hKf := (hcont.mono hI).preimage_isClosed_of_isClosed hK.isClosed hK.isClosed
  have hmeas : MeasurableSet (K \ (f ⁻¹' K)) := by
    convert! hK.isClosed.measurableSet.diff hKf.measurableSet using 1; ext; simp; tauto
  calc volume (K \ (f ⁻¹' K)) ≤ 2 * volume (f '' (K \ (f ⁻¹' K))) := hvol _ (sdiff_subset.trans hI) hmeas
       _ ≤ 2 * volume (U \ K) := by
         gcongr; rintro _ ⟨t,ht,rfl⟩; exact ⟨hm t ht.1, ht.2⟩
       _ ≤ 2 * (ε/2) := by gcongr
       _ = ε := by rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

/-- Positive-size overlap version, useful for exact incidences and null marginal exclusions. -/
theorem pull_overlap
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (z,t))
    (hd : ∀ t ∈ Icc a b, HasDerivAt (fun s => F (z,s)) 1 t)
    {K : Set ℝ} (hK : IsCompact K) (hI : K ⊆ Icc a b) (hfix : ∀ t ∈ K, F (z,t) = t)
    (hpos : 0 < volume K) :
    ∀ᶠ u in 𝓝 z, 0 < volume (K ∩ ((fun t => F (u,t)) ⁻¹' K)) := by
  filter_upwards [(pull_compact hc hd hK hI hfix).eventually (gt_mem_nhds hpos)] with u hu
  by_contra! h
  have hz := nonpos_iff_eq_zero.mp h
  have hv := measure_le_inter_add_sdiff K ((fun t => F (u,t)) ⁻¹' K) (μ := volume)
  rw [hz, zero_add] at hv
  exact hu.not_ge hv

end HNLocal.Trace
