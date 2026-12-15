import Submission.Model

/-!
# Stationary two-point correlations

We average in the compact convex set of two-point arrays realized by probability
laws on `Config`. Translations and rotations act by reindexing these arrays.
First impose invariance under all translations, then average over rotations,
which preserve translation invariance.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace HN.Harm

/-! ### Commuting reindexings of a compact convex set of arrays -/

section
variable {ι : Type*} {K : Set (ι → ℝ)}

private def unchanged (T : ι → ι) : Set (ι → ℝ) := {x | ∀ p, x (T p) = x p}

private lemma isClosed_unchanged (T : ι → ι) : IsClosed (unchanged T) := by
  rw [unchanged, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) (continuous_apply _)

private lemma convex_unchanged (T : ι → ι) : Convex ℝ (unchanged T) := by
  intro x hx y hy a b _ _ _ p
  simp only [Pi.add_apply, Pi.smul_apply, hx p, hy p]

/-- A cluster point of the orbit averages is fixed: in each coordinate the
change under `T` tends to zero, since that coordinate is bounded on `K`. -/
private lemma exists_unchanged (hc : IsCompact K) (hv : Convex ℝ K) (hne : K.Nonempty)
    (T : ι → ι) (hT : ∀ x ∈ K, x ∘ T ∈ K) : (K ∩ unchanged T).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have hmem (n : ℕ) : x ∘ T^[n] ∈ K := by
    induction n with
    | zero => exact hx
    | succ n ih => exact hT _ ih
  have havg : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T x n ∈ K := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he : birkhoffAverage ℝ T x n =
        ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ • (x ∘ T^[i]) := by
      funext p
      simp only [birkhoffAverage, birkhoffSum, Finset.smul_sum, Finset.sum_apply,
        Pi.smul_apply, Function.comp_apply]
    rw [he]
    refine hv.sum_mem (fun _ _ => by positivity) ?_ (fun i _ => hmem i)
    simp [nsmul_eq_mul, hn.ne']
  obtain ⟨y, hy, hlim⟩ := hc.exists_mapClusterPt_of_frequently havg.frequently
  refine ⟨y, hy, fun p => sub_eq_zero.mp ?_⟩
  have hb : Bornology.IsBounded (range fun n : ℕ => x (T^[n] p)) := by
    refine (hc.image (continuous_apply p)).isBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨_, hmem n, rfl⟩
  have hd : Continuous (fun f : ι → ℝ => f (T p) - f p) :=
    (continuous_apply _).sub (continuous_apply _)
  have h := hlim.continuousAt_comp hd.continuousAt
  exact eq_of_nhds_neBot (h.clusterPt.mono
    (tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ hb)).neBot

/-- Finite families are handled by restricting to the fixed sets of the
previous maps. Compactness then handles the whole family. -/
private lemma common_unchanged {J : Type*} (hc : IsCompact K) (hv : Convex ℝ K)
    (hne : K.Nonempty) (T : J → ι → ι) (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hT : ∀ i, ∀ x ∈ K, x ∘ T i ∈ K) : (K ∩ ⋂ i, unchanged (T i)).Nonempty := by
  classical
  apply hc.inter_iInter_nonempty _ (fun _ => isClosed_unchanged _)
  intro F
  induction F using Finset.induction_on with
  | empty => simpa using hne
  | @insert i F _ ih =>
    have hs : ∀ x ∈ K ∩ ⋂ j ∈ F, unchanged (T j),
        x ∘ T i ∈ K ∩ ⋂ j ∈ F, unchanged (T j) := by
      intro x hx
      refine ⟨hT i _ hx.1, mem_iInter₂.mpr ?_⟩
      intro j hj p
      change x (T i (T j p)) = x (T i p)
      rw [hcomm i j p]
      exact mem_iInter₂.mp hx.2 j hj (T i p)
    obtain ⟨x, ⟨hx, hF⟩, hi⟩ := exists_unchanged
      (hc.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_unchanged _))
      (hv.inter (convex_iInter₂ fun _ _ => convex_unchanged _)) ih (T i) hs
    refine ⟨x, hx, mem_iInter₂.mpr ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact mem_iInter₂.mp hF j hj

end

/-! ### Realizable two-point arrays with zeros on unit pairs -/

private def correlation (μ : ProbabilityMeasure Config) (p : A × A) : ℝ :=
  ∫ c, same p.1 p.2 c ∂μ

private lemma continuous_correlation : Continuous correlation := by
  apply continuous_pi
  intro p
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨same p.1 p.2, continuous_same _ _⟩ : C(Config, ℝ))

private def kernels : Set (A × A → ℝ) :=
  range correlation ∩ {x | ∀ z w : A, ‖z-w‖ = 1 → x (z,w) = 0}

private lemma kernels_compact : IsCompact kernels := by
  apply (isCompact_range continuous_correlation).inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) continuous_const

private lemma kernels_convex : Convex ℝ kernels := by
  unfold kernels
  apply Convex.inter
  · rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
    let μ' := NNReal.mk a ha • (μ : Measure Config)
    let ν' := NNReal.mk b hb • (ν : Measure Config)
    have hprob : IsProbabilityMeasure (μ' + ν') := by
      rw [isProbabilityMeasure_iff_real, measureReal_add_apply]
      simpa [μ', ν'] using hab
    refine ⟨⟨μ' + ν', hprob⟩, ?_⟩
    funext p
    change (∫ c, same p.1 p.2 c ∂(μ' + ν')) = _
    rw [integral_add_measure (integrable_same μ' _ _) (integrable_same ν' _ _)]
    unfold μ' ν'
    rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    rfl
  · intro x hx y hy a b _ _ _ z w h
    simp only [Pi.add_apply, Pi.smul_apply, hx z w h, hy z w h, smul_zero, add_zero]

private lemma kernels_nonempty (c : Config) (hc : Proper c) : kernels.Nonempty := by
  let μ : ProbabilityMeasure Config := ⟨Measure.dirac c, inferInstance⟩
  refine ⟨correlation μ, ⟨μ, rfl⟩, ?_⟩
  intro z w h
  change (∫ x, same z w x ∂Measure.dirac c) = 0
  rw [integral_dirac]
  exact if_neg (hc z w h)

/-- Pulling back the colorings realizes the reindexed array. -/
private lemma kernels_reindex (g : A → A) (hg : ∀ z w : A, ‖z-w‖ = 1 → ‖g z-g w‖ = 1)
    (x : A × A → ℝ) (hx : x ∈ kernels) : x ∘ Prod.map g g ∈ kernels := by
  refine ⟨?_, fun z w h => hx.2 _ _ (hg z w h)⟩
  obtain ⟨μ, rfl⟩ := hx.1
  have h : Continuous (fun c : Config => c ∘ g) := continuous_pi fun _ => continuous_apply _
  refine ⟨μ.map h.measurable.aemeasurable, ?_⟩
  funext p
  exact integral_map h.measurable.aemeasurable (continuous_same p.1 p.2).aestronglyMeasurable

/-! ### Translation and rotation invariance -/

private def shiftPair (a : A) : A × A → A × A := Prod.map (a + ·) (a + ·)

private def turnPair (u : {u : A // ‖u‖ = 1}) : A × A → A × A :=
  Prod.map (u.1 * ·) (u.1 * ·)

private def stationaryKernels : Set (A × A → ℝ) := kernels ∩ ⋂ a, unchanged (shiftPair a)

private lemma stationaryKernels_nonempty (c : Config) (hc : Proper c) :
    stationaryKernels.Nonempty := by
  apply common_unchanged kernels_compact kernels_convex (kernels_nonempty c hc) shiftPair
  · intro a b p
    exact Prod.ext (add_left_comm a b p.1) (add_left_comm a b p.2)
  · intro a
    apply kernels_reindex (a + ·)
    intro z w h
    rwa [add_sub_add_left_eq_sub]

private lemma turn_stationary (u : {u : A // ‖u‖ = 1}) (x : A × A → ℝ)
    (hx : x ∈ stationaryKernels) : x ∘ turnPair u ∈ stationaryKernels := by
  have hg (z w : A) (h : ‖z-w‖ = 1) : ‖u.1 * z - u.1 * w‖ = 1 := by
    rw [← mul_sub, norm_mul, u.property, h, one_mul]
  refine ⟨kernels_reindex (u.1 * ·) hg x hx.1, mem_iInter.mpr ?_⟩
  intro a p
  change x (u.1 * (a+p.1), u.1 * (a+p.2)) = x (u.1 * p.1, u.1 * p.2)
  rw [mul_add, mul_add]
  exact mem_iInter.mp hx.2 (u.1 * a) (turnPair u p)

/-- A proper coloring yields a random coloring with stationary, radial
same-color correlations vanishing at unit distance. -/
theorem invariant_model (c : Config) (hc : Proper c) :
    ∃ (σ : Measure Config) (f : A → ℝ), IsProbabilityMeasure σ ∧ Model σ f := by
  have hk : IsCompact stationaryKernels :=
    kernels_compact.inter_right (isClosed_iInter fun _ => isClosed_unchanged _)
  have hv : Convex ℝ stationaryKernels :=
    kernels_convex.inter (convex_iInter fun _ => convex_unchanged _)
  have hcomm : ∀ u v, Function.Commute (turnPair u) (turnPair v) := by
    intro u v p
    exact Prod.ext (mul_left_comm u.1 v.1 p.1) (mul_left_comm u.1 v.1 p.2)
  obtain ⟨x, ⟨⟨⟨μ, hμ⟩, hzero⟩, hshift⟩, hturn⟩ :=
    common_unchanged hk hv (stationaryKernels_nonempty c hc) turnPair hcomm turn_stationary
  refine ⟨μ, fun z => x (z,0), μ.property, ?_⟩
  constructor
  · intro z w
    change correlation μ (z,w) = x (z-w,0)
    rw [hμ]
    simpa [shiftPair] using mem_iInter.mp hshift w (z-w,0)
  · intro u hu z
    simpa [turnPair] using mem_iInter.mp hturn ⟨u, hu⟩ (z,0)
  · exact hzero 1 0 (by simp)

end HN.Harm
