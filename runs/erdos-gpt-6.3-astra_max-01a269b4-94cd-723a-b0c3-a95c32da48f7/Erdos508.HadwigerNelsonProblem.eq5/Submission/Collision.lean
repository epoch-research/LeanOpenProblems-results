import Submission.GaussAverage

/-!
# Collisions of trajectories over the base

Sample two characters independently conditional on their common base. Their
ratio has a uniformly positive real Fourier coefficient at every unit, by
Jensen's inequality and radiality. Spinning these coefficients forces a
positive chance of equal trajectories. A countable family of measurable
prediction sets captures the conditional trajectory atoms.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal ComplexConjugate
noncomputable section
namespace HN.Harm
namespace Collision

variable (μ : Measure X) [IsProbabilityMeasure μ]

private abbrev fiber : Kernel (Den → Obs) X := condDistrib id base μ

/-- The two samples drawn independently over the same base. -/
private abbrev pairs : Measure (X × X) := (fiber μ ×ₖ fiber μ) ∘ₘ μ.map base

/-- Averaging the common conditional marginal gives the original law. -/
private lemma marginal : fiber μ ∘ₘ μ.map base = μ := by
  rw [fiber, condDistrib_comp_map continuous_base.measurable.aemeasurable aemeasurable_id,
    Measure.map_id]

private lemma supported :
    ∀ᵐ y ∂μ.map base, ∀ᵐ χ ∂fiber μ y, base χ = y := by
  refine Measure.ae_ae_of_ae_compProd (κ := fiber μ) (p := fun p => base p.2 = p.1) ?_
  rw [fiber, compProd_map_condDistrib aemeasurable_id]
  refine (ae_map_iff (continuous_base.measurable.prodMk measurable_id).aemeasurable
    (isClosed_eq (continuous_base.comp continuous_snd) continuous_fst).measurableSet).2 ?_
  exact Eventually.of_forall fun _ => rfl

private lemma ae_pairs {P : X × X → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ y ∂μ.map base, ∀ᵐ χ ∂fiber μ y, ∀ᵐ ψ ∂fiber μ y, P (χ, ψ)) :
    ∀ᵐ p ∂pairs μ, P p := by
  refine Measure.ae_comp_of_ae_ae hP ?_
  filter_upwards [h] with y hy
  rw [Kernel.prod_apply, Measure.ae_prod_iff_ae_ae hP]
  exact hy

private lemma same_base : ∀ᵐ p ∂pairs μ, base p.1 = base p.2 := by
  refine ae_pairs μ (isClosed_eq (continuous_base.comp continuous_fst)
    (continuous_base.comp continuous_snd)).measurableSet ?_
  filter_upwards [supported μ] with y hy
  filter_upwards [hy] with χ hχ
  filter_upwards [hy] with ψ hψ using hχ.trans hψ.symm

/-- Bochner integration against a mixture, including integrability of the inner means. -/
private lemma mixture {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure Y} {κ : Kernel Y Z} {f : Z → E}
    (hf : Integrable f (κ ∘ₘ ν)) :
    Integrable (fun y => ∫ z, f z ∂κ y) ν ∧
      (∫ z, f z ∂(κ ∘ₘ ν)) = ∫ y, ∫ z, f z ∂κ y ∂ν := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact ⟨hf.integral_comp, Kernel.integral_comp hf⟩

private def corr (u : A) (p : X × X) : ℝ := (ev u (p.1 / p.2)).re

private lemma corr_bound (u : A) (p : X × X) : ‖corr u p‖ ≤ 1 := by
  rw [corr, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (ev_norm _ _).le

private lemma integrable_ratio (u : A) (ν : Measure (X × X)) [IsFiniteMeasure ν] :
    Integrable (fun p => ev u (p.1 / p.2)) ν :=
  .of_bound ((continuous_ev u).comp (continuous_fst.div' continuous_snd)).aestronglyMeasurable
    1 (.of_forall fun _ => (ev_norm _ _).le)

private lemma integrable_corr (u : A) (ν : Measure (X × X)) [IsFiniteMeasure ν] :
    Integrable (corr u) ν := (integrable_ratio u ν).re

/-- Independence converts the real correlation into a squared modulus. -/
private lemma corr_prod (u : A) (ν : Measure X) [IsFiniteMeasure ν] :
    (∫ p, corr u p ∂ν.prod ν) = ‖∫ χ, ev u χ ∂ν‖ ^ 2 := by
  unfold corr
  rw [← RCLike.re_eq_complex_re, integral_re (integrable_ratio u _), RCLike.re_eq_complex_re]
  simp_rw [ev_div]
  rw [integral_prod_mul (ev u) (fun χ => conj (ev u χ)), integral_conj, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma corr_lower (u : A) :
    ‖∫ χ, ev u χ ∂μ‖ ^ 2 ≤ ∫ p, corr u p ∂pairs μ := by
  have : IsProbabilityMeasure (μ.map base) :=
    Measure.isProbabilityMeasure_map continuous_base.measurable.aemeasurable
  obtain ⟨hi, he⟩ := mixture (integrable_ev u (fiber μ ∘ₘ μ.map base))
  obtain ⟨hi₂, he₂⟩ := mixture (integrable_corr u (pairs μ))
  rw [marginal] at he
  rw [he, he₂]
  simp_rw [Kernel.prod_apply, corr_prod] at hi₂ ⊢
  have hc : ConvexOn ℝ univ (fun z : ℂ => ‖z‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  exact hc.map_integral_le (by fun_prop) isClosed_univ (.of_forall fun _ => mem_univ _) hi hi₂

private lemma radial_lower (hr : Radial μ) (u : A) (hu : ‖u‖ = 1) :
    ‖∫ χ, ev 1 χ ∂μ‖ ^ 2 ≤ ∫ p, corr u p ∂pairs μ := by
  have he : (∫ χ, ev 1 χ ∂μ) = ∫ χ, ev u χ ∂μ := by
    calc
      _ = ∫ χ, ev 1 χ ∂μ.map (act u) := by rw [(hr u hu).map_eq]
      _ = _ := by
        rw [integral_map (hr u hu).measurable.aemeasurable (continuous_ev _).aestronglyMeasurable]
        simp only [ev_act, mul_one]
  rw [he]
  exact corr_lower μ u

/-! ## Averaging the correlations -/

private def spinMean (n : ℕ) (p : X × X) : ℝ :=
  (∑ k ∈ Finset.range (5 ^ n), corr (spin n k) p) / (5 : ℝ) ^ n

private lemma spinMean_bound (n : ℕ) (p : X × X) : ‖spinMean n p‖ ≤ 1 := by
  rw [spinMean, norm_div, Real.norm_of_nonneg (show 0 ≤ (5 : ℝ) ^ n by positivity),
    div_le_one (by positivity)]
  calc
    _ ≤ ∑ _k ∈ Finset.range (5 ^ n), (1 : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => corr_bound (spin n k) p)
    _ = (5 : ℝ) ^ n := by simp

private lemma integrable_spinMean (n : ℕ) : Integrable (spinMean n) (pairs μ) := by
  unfold spinMean
  exact (integrable_finsetSum _ (fun k _ => integrable_corr (spin n k) _)).div_const _

private lemma spinMean_lower (hr : Radial μ) (n : ℕ) :
    ‖∫ χ, ev 1 χ ∂μ‖ ^ 2 ≤ ∫ p, spinMean n p ∂pairs μ := by
  unfold spinMean
  rw [integral_div, integral_finsetSum _ fun k _ => integrable_corr (spin n k) _,
    le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _k ∈ Finset.range (5 ^ n), ‖∫ χ, ev 1 χ ∂μ‖ ^ 2 := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun k _ => radial_lower μ hr _ (norm_spin n k)

private lemma spinMean_zero (p : X × X) (hb : base p.1 = base p.2)
    (ht : traj p.1 ≠ traj p.2) : Tendsto (fun n => spinMean n p) atTop (𝓝 0) := by
  have hi : base (p.1 / p.2) = base 1 := by
    funext d
    rw [base, base, obs_one, obs_div]
    exact congrFun hb d
  have hne : traj (p.1 / p.2) ≠ traj 1 := by
    intro h
    apply ht
    funext n
    have he := congrFun h n
    rw [traj, traj, obs_one, obs_div] at he
    exact he
  apply EventuallyEq.tendsto
  filter_upwards [spin_cancel _ hi hne] with n hn
  simp only [spinMean, corr, ← Complex.re_sum, hn, Complex.zero_re, zero_div]

private def collisions : Set (X × X) := {p | traj p.2 = traj p.1}

private lemma measurable_collisions : MeasurableSet collisions :=
  (isClosed_eq (continuous_traj.comp continuous_snd) (continuous_traj.comp continuous_fst)).measurableSet

/-- With no collisions the spin means would tend to zero almost everywhere,
contradicting the uniform positive lower bound on their integrals. -/
private lemma collision_pos (hr : Radial μ) (hn : (∫ χ, ev 1 χ ∂μ) ≠ 0) :
    0 < pairs μ collisions := by
  apply pos_iff_ne_zero.mpr
  intro h0
  have hlim : ∀ᵐ p ∂pairs μ, Tendsto (fun n => spinMean n p) atTop (𝓝 0) := by
    filter_upwards [same_base μ, compl_mem_ae_iff.mpr h0] with p hb ht
    exact spinMean_zero p hb (fun h => ht h.symm)
  have ht := tendsto_integral_of_dominated_convergence (F := spinMean) (f := fun _ => 0)
    (fun _ => 1) (fun n => (integrable_spinMean μ n).1) (integrable_const _)
    (fun n => .of_forall (spinMean_bound n)) hlim
  rw [integral_zero] at ht
  exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).not_ge
    (ge_of_tendsto ht (.of_forall (spinMean_lower μ hr)))

/-! ## Detecting atoms by a countable family of strict majorities -/

private abbrev future (y : Den → Obs) : Measure (ℕ → Obs) := (fiber μ y).map traj

/-- A character is selected when its trajectory has more than half the conditional
mass in `U` and belongs to `U`. We compare with the sum to avoid division. -/
private def majority (U : Set (ℕ → Obs)) : Set X :=
  {χ | traj χ ∈ U ∧ future μ (base χ) U <
    future μ (base χ) {traj χ} + future μ (base χ) {traj χ}}

private lemma measurable_majority {U : Set (ℕ → Obs)} (hU : MeasurableSet U) :
    MeasurableSet (majority μ U) := by
  have hm : Measurable fun χ => future μ (base χ) U := by
    simp_rw [future, Measure.map_apply continuous_traj.measurable hU]
    exact ((fiber μ).measurable_coe (hU.preimage continuous_traj.measurable)).comp
      continuous_base.measurable
  have ha : Measurable fun χ => future μ (base χ) {traj χ} := by
    simp_rw [future, Measure.map_apply continuous_traj.measurable (measurableSet_singleton _)]
    exact Kernel.measurable_kernel_prodMk_left
      (κ := (fiber μ).comap base continuous_base.measurable) measurable_collisions
  exact (hU.preimage continuous_traj.measurable).inter (measurableSet_lt hm (ha.add ha))

private lemma majority_predicts (U : Set (ℕ → Obs)) : Predicts (majority μ U) := by
  rintro χ ⟨hχ, hχ'⟩ ψ ⟨hψ, hψ'⟩ hb
  rw [← hb] at hψ'
  by_contra hne
  let ν := future μ (base χ)
  have hsum : ν {traj χ} + ν {traj ψ} ≤ ν U := by
    rw [← measure_union (disjoint_singleton.mpr hne) (measurableSet_singleton _)]
    exact measure_mono (union_subset (singleton_subset_iff.mpr hχ) (singleton_subset_iff.mpr hψ))
  rcases le_total (ν {traj χ}) (ν {traj ψ}) with h | h
  · exact hχ'.not_ge ((add_le_add le_rfl h).trans hsum)
  · exact hψ'.not_ge ((add_le_add h le_rfl).trans hsum)

/-- Outer regularity at a singleton makes any atom a strict majority locally. -/
private lemma mem_majority (χ : X) (h : future μ (base χ) {traj χ} ≠ 0) :
    ∃ U ∈ countableBasis (ℕ → Obs), χ ∈ majority μ U := by
  obtain ⟨V, hV, hVo, hVμ⟩ := ({traj χ} : Set (ℕ → Obs)).exists_isOpen_lt_add
    (measure_ne_top (future μ (base χ)) _) h
  obtain ⟨U, hU, hχ, hs⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open
    (hV (mem_singleton _)) hVo
  exact ⟨U, hU, hχ, (measure_mono hs).trans_lt hVμ⟩

private lemma collision_null (h : ∀ᵐ χ ∂μ, future μ (base χ) {traj χ} = 0) :
    pairs μ collisions = 0 := by
  have hκ : ∀ᵐ y ∂μ.map base, ∀ᵐ χ ∂fiber μ y, future μ (base χ) {traj χ} = 0 := by
    refine Measure.ae_ae_of_ae_comp (κ := fiber μ) ?_
    rw [marginal]
    exact h
  apply compl_mem_ae_iff.mp
  refine ae_pairs μ (P := fun p => p ∈ collisionsᶜ) measurable_collisions.compl ?_
  filter_upwards [supported μ, hκ] with y hy hκy
  filter_upwards [hy, hκy] with χ hχ ha
  rw [hχ, future, Measure.map_apply continuous_traj.measurable (measurableSet_singleton _)] at ha
  exact compl_mem_ae_iff.mpr ha

private lemma majority_pos (h : 0 < pairs μ collisions) :
    ∃ U ∈ countableBasis (ℕ → Obs), 0 < μ (majority μ U) := by
  by_contra! hnone
  apply h.ne'
  apply collision_null μ
  have hae : ∀ᵐ χ ∂μ, ∀ U ∈ countableBasis (ℕ → Obs), χ ∉ majority μ U := by
    rw [ae_ball_iff (countable_countableBasis _)]
    intro U hU
    exact compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp (hnone U hU))
  filter_upwards [hae] with χ hχ
  by_contra ha
  obtain ⟨U, hU, hmem⟩ := mem_majority μ χ ha
  exact hχ U hU hmem

private lemma compact_predictor (h : 0 < pairs μ collisions) :
    ∃ K : Set X, IsCompact K ∧ 0 < μ K ∧ Predicts K := by
  obtain ⟨U, hU, hμ⟩ := majority_pos μ h
  have hm := measurable_majority μ (isOpen_of_mem_countableBasis hU).measurableSet
  obtain ⟨K, hK, hc, hp⟩ := hm.exists_lt_isCompact hμ
  exact ⟨K, hc, hp, fun χ hχ ψ hψ => majority_predicts μ U χ (hK hχ) ψ (hK hψ)⟩

end Collision

/-- A nonzero first Fourier coefficient of a radial probability measure gives a
compact set of positive measure on which the base determines the trajectory. -/
theorem exists_predictor (μ : Measure X) [IsProbabilityMeasure μ] (hr : Radial μ)
    (hn : (∫ χ, ev 1 χ ∂μ) ≠ 0) : ∃ K : Set X, IsCompact K ∧ 0 < μ K ∧ Predicts K :=
  Collision.compact_predictor μ (Collision.collision_pos μ hr hn)

end HN.Harm
