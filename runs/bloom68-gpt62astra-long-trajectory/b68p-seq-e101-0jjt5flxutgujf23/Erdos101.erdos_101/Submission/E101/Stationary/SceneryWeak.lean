import Submission.E101.Stationary.SceneryBorel

/-! # Recovering weak convergence in a preassigned Polish presentation

A topological embedding into the Hilbert cube need not have closed image.
Use portmanteau on open preimages (the limiting law is already on the domain),
not a continuous extension of every bounded test from the image. Only a
countable list of tests on a compact target and total mass need to be recorded.
-/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Topology TopologicalSpace Filter Function Set
open scoped BoundedContinuousFunction ENNReal ProbabilityTheory
noncomputable section

private theorem prob_weak_dense {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y] [BorelSpace Y]
    {P : ℕ → ProbabilityMeasure Y} {p : ProbabilityMeasure Y} (h : ∀ j,
      Tendsto (fun n => ∫ y, denseSeq C(Y,ℝ) j y ∂(P n : Measure Y)) atTop (𝓝 (∫ y, denseSeq C(Y,ℝ) j y ∂(p : Measure Y)))) :
    Tendsto P atTop (𝓝 p) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr; intro f
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨j,hj⟩ := (denseRange_denseSeq C(Y,ℝ)).exists_dist_lt f.toContinuousMap (show 0 < ε/3 by positivity)
  let d := denseSeq C(Y,ℝ) j
  have hb (m : Measure Y) [IsProbabilityMeasure m] : dist (∫ y, f y ∂m) (∫ y, d y ∂m) < ε/3 := by
    have hd : Integrable d m := (BoundedContinuousFunction.mkOfCompact d).integrable m
    rw [dist_eq_norm, ← integral_sub (f.integrable m) hd]
    have ht := norm_integral_le_of_norm_le_const (μ := m) (ae_of_all _ fun y => (f.toContinuousMap - d).norm_coe_le_norm y)
    rw [probReal_univ, mul_one] at ht
    exact ht.trans_lt (by simpa only [dist_eq_norm,d] using hj)
  filter_upwards [(Metric.tendsto_nhds.mp (h j)) (ε/3) (by positivity)] with n hn
  exact (dist_triangle4_right _ _ (∫ y, d y ∂(P n : Measure Y)) (∫ y, d y ∂(p : Measure Y))).trans_lt (by linarith [hb (P n), hb p])

/-- Countable convergence criterion for an embedded space. No compactness of
`Z` or closed-image assumption. -/
theorem weak_of_embed_dense {Z B : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z] [Nonempty Z]
    [MeasurableSpace B] [TopologicalSpace B] [MetrizableSpace B] [CompactSpace B] [BorelSpace B]
    (e : Z → B) (he : IsEmbedding e) (P : ℕ → FiniteMeasure Z) (p : FiniteMeasure Z)
    (hm : Tendsto (fun n => (P n).mass) atTop (𝓝 p.mass)) (ht : ∀ j,
      Tendsto (fun n => ∫ z, denseSeq C(B,ℝ) j (e z) ∂(P n : Measure Z)) atTop
        (𝓝 (∫ z, denseSeq C(B,ℝ) j (e z) ∂(p : Measure Z)))) : Tendsto P atTop (𝓝 p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  have hmass := p.mass_nonzero_iff.mpr hp
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto hp).mp ⟨?_,hm⟩
  let N (m : FiniteMeasure Z) := m.normalize.map he.continuous.measurable.aemeasurable
  have normed : Tendsto (fun n => N (P n)) atTop (𝓝 (N p)) := by
    apply prob_weak_dense; intro j
    let d := denseSeq C(B,ℝ) j
    have hn (m : FiniteMeasure Z) (hx : m ≠ 0) : (∫ y, d y ∂(N m : Measure B)) = (m.mass : ℝ)⁻¹ * ∫ z, d (e z) ∂(m : Measure Z) := by
      dsimp only [N]; rw [ProbabilityMeasure.toMeasure_map, integral_map he.continuous.measurable.aemeasurable d.measurable.aestronglyMeasurable,
        m.toMeasure_normalize_eq_of_nonzero hx, integral_smul_nnreal_measure]; simp only [NNReal.smul_def, NNReal.coe_inv, smul_eq_mul]
    rw [hn p hp]
    apply (((NNReal.tendsto_coe.mpr hm).inv₀ (by exact_mod_cast hmass)).mul (ht j)).congr'
    filter_upwards [hm.eventually_ne hmass] with n h using (hn _ ((P n).mass_nonzero_iff.mp h)).symm
  apply tendsto_of_forall_isOpen_le_liminf_nat'; intro G hG
  obtain ⟨U,hU,rfl⟩ := he.isInducing.isOpen_iff.mp hG
  simpa only [N, ProbabilityMeasure.toMeasure_map, Measure.map_apply he.continuous.measurable hU.measurableSet] using
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto normed hU

/-- The bounded rerooting boundary defect for actual corner tests is
insensitive even to the choice of compatible topology. -/
theorem tendsto_joint_shift_sub {Y : Type*} [MeasurableSpace Y] {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (z : ℕ → Site → Y) (W : Window) (g : Site) (f : Plane × Y → ℝ) (hf : Measurable f) {M : ℝ} (hM : ∀ v, ‖f v‖ ≤ M) :
    Tendsto (fun n => (∫ v, f v ∂jointLaw W (R n) g (z n)) - ∫ v, f v ∂jointLaw W (R n) 0 (z n)) atTop (𝓝 0) := by
  let zz n (p : Site) := (location (R n) p,z n p)
  let u n := f ∘ zz n ∘ cell (R n)
  have hm n : Measurable (u n) := hf.comp ((measurable_of_countable _).comp (measurable_cell _))
  have h (k : Site) := tendsto_rounded_defect W k hR u hm (fun _ _ => hM _)
  have hh := (h g).sub (h 0)
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [hR.eventually_gt_atTop 0] with n hn
  have ee (k : Site) : ∫ v, f v ∂jointLaw W (R n) k (z n) = ∫ q in W.rounded k (R n), u n q := by
    change (∫ v, f v ∂areaLaw W (R n) (fun p => zz n (k+p))) = _
    rw [← map_cell_rounded W k (R n) hn (zz n)]
    exact integral_map ((measurable_of_countable _).comp (measurable_cell _)).aemeasurable hf.aestronglyMeasurable
  simp only [ee]; abel

end
end E101.Stationary.Scenery
