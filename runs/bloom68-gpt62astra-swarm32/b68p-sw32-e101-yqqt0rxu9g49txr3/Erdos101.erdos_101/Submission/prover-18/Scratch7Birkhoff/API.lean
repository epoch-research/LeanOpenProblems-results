import Submission.Scratch7Birkhoff.Main

/-!
# Nonergodic pointwise time averages

The representative used below is `LeanPool.PointwiseBirkhoff.invCondexp μ T f`, that is,
the conditional expectation of `f` onto `MeasurableSpace.invariants T`. The averages start
with `f x` (iterate zero). No ergodicity assumption is needed.
-/

open Filter MeasureTheory MeasurableSpace LeanPool.PointwiseBirkhoff
open scoped MeasureTheory Topology

namespace Scratch7Birkhoff

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α} {f : α → ℝ} {s : Set α}

omit [MeasurableSpace α] in
theorem birkhoffAverage_eq_sum_div (n : ℕ) (x : α) :
    birkhoffAverage ℝ T f n x = (∑ k ∈ Finset.range n, f (T^[k] x)) / (n : ℝ) := by
  simp [birkhoffAverage, birkhoffSum, div_eq_inv_mul]

theorem integrable_of_ae_abs_le [IsFiniteMeasure μ] (hf : AEMeasurable f μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (by simpa only [Real.norm_eq_abs] using hC)⟩

theorem invCondexp_integrable : Integrable (invCondexp μ T f) μ := integrable_condExp

theorem invCondexp_measurable : Measurable (invCondexp μ T f) :=
  stronglyMeasurable_condExp.measurable.le (invariants_le T)

/-- The specified representative is exactly invariant, not just invariant almost everywhere. -/
theorem invCondexp_comp : invCondexp μ T f ∘ T = invCondexp μ T f :=
  comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable

theorem setIntegral_invCondexp [IsFiniteMeasure μ] (hf : Integrable f μ)
    (hs : MeasurableSet s) (hTs : T ⁻¹' s = s) :
    ∫ x in s, invCondexp μ T f x ∂μ = ∫ x in s, f x ∂μ :=
  setIntegral_condExp (invariants_le T) hf ⟨hs, hTs⟩

/-- Even invariance of the set modulo null sets suffices. -/
theorem setIntegral_invCondexp_of_ae_invariant [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) (hs : NullMeasurableSet s μ) (hTs : T ⁻¹' s =ᵐ[μ] s) :
    ∫ x in s, invCondexp μ T f x ∂μ = ∫ x in s, f x ∂μ := by
  obtain ⟨t, ht, hts, hTt⟩ := hT.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae hs hTs
  rw [← Measure.restrict_congr_set hts]
  exact setIntegral_invCondexp hf ht hTt

/-- The bounded-observable API. For the convergence statement with only integrability, use
`LeanPool.PointwiseBirkhoff.birkhoffErgodicTheorem' μ hT hf`. -/
theorem birkhoff_bounded [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hf : AEMeasurable f μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, |f x| ≤ C) :
    (∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (invCondexp μ T f x))) ∧
    (∀ s : Set α, MeasurableSet s → T ⁻¹' s = s →
      ∫ x in s, invCondexp μ T f x ∂μ = ∫ x in s, f x ∂μ) := by
  have hi := integrable_of_ae_abs_le hf hC
  exact ⟨birkhoffErgodicTheorem' μ hT hi, fun _ hs hTs => setIntegral_invCondexp hi hs hTs⟩

/-- In fact each positive-length average has the right invariant-set integral. -/
theorem setIntegral_birkhoffAverage (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (hs : MeasurableSet s) (hTs : T ⁻¹' s = s) {n : ℕ} (hn : n ≠ 0) :
    ∫ x in s, birkhoffAverage ℝ T f n x ∂μ = ∫ x in s, f x ∂μ := by
  have hr : MeasurePreserving T (μ.restrict s) (μ.restrict s) := by
    simpa only [hTs] using hT.restrict_preimage hs
  have step (k : ℕ) : ∫ x in s, f (T^[k] x) ∂μ = ∫ x in s, f x ∂μ := by
    have hk := hr.iterate k
    rw [← integral_map hk.aemeasurable, hk.map_eq]
    rw [hk.map_eq]
    exact hf.restrict.aestronglyMeasurable
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, integral_const_mul]
  rw [integral_finsetSum (Finset.range n) (f := fun k x => f (T^[k] x))
    (fun k _ => iterates_integrable _ (i := k) hr hf.restrict)]
  simp [step, nsmul_eq_mul, hn]

theorem tendsto_setIntegral_birkhoffAverage (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (hs : MeasurableSet s) (hTs : T ⁻¹' s = s) :
    Tendsto (fun n => ∫ x in s, birkhoffAverage ℝ T f n x ∂μ) atTop (𝓝 (∫ x in s, f x ∂μ)) := by
  apply tendsto_const_nhds.congr'
  exact (eventually_gt_atTop 0).mono fun _ hn => (setIntegral_birkhoffAverage hT hf hs hTs hn.ne').symm

/-- A measurable automorphism and its inverse have the very same invariant σ-algebra. -/
theorem invariants_symm (e : α ≃ᵐ α) :
    invariants (e.symm : α → α) = invariants (e : α → α) := by
  have le_symm (u : α ≃ᵐ α) : invariants (u : α → α) ≤ invariants (u.symm : α → α) := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    calc u.symm ⁻¹' t = u.symm ⁻¹' (u ⁻¹' t) := congrArg _ ht.2.symm
         _ = t := u.symm_preimage_preimage t
  exact le_antisymm (le_symm e.symm) (le_symm e)

theorem invCondexp_symm (e : α ≃ᵐ α) : invCondexp μ e.symm f = invCondexp μ e f := by
  unfold invCondexp
  rw [invariants_symm]

/-- On a single conull set the forward and the backward time averages converge to the same
real number at each point. The integral formulas above therefore describe both limits. -/
theorem birkhoff_two_sided [IsProbabilityMeasure μ] (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ)
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ e f n x) atTop (𝓝 (invCondexp μ e f x)) ∧
      Tendsto (fun n => birkhoffAverage ℝ e.symm f n x) atTop (𝓝 (invCondexp μ e f x)) := by
  have hb := birkhoffErgodicTheorem' μ (MeasurePreserving.symm e he) hf
  rw [invCondexp_symm] at hb
  exact (birkhoffErgodicTheorem' μ he hf).and hb

end Scratch7Birkhoff
