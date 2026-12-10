import FormalConjecturesUtil

/-!
# Relative weak convergence over a fixed marginal

The fixed marginal is essential: weak convergence alone does not preserve integrals of
Borel tests. Here `F : X → C(K, ℝ)` may even have an unbounded, integrable sup norm.
Approximation in `L¹(P; C(K, ℝ))` bounds the error simultaneously for every joint law
with first marginal `P`.
-/
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology BoundedContinuousFunction

namespace E101Relative

variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
  [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Evaluating an integrable continuous-mark-valued field is integrable under every
joint measure with the prescribed first marginal. No independence is used. -/
theorem integrable_eval_of_fst {ν : Measure (X × K)} {P : Measure X}
    (hm : MeasurePreserving Prod.fst ν P) {F : X → C(K, ℝ)} (hF : Integrable F P) :
    Integrable (fun z : X × K => F z.1 z.2) ν := by
  apply (hm.integrable_comp_of_integrable hF.norm).mono'
  · exact (continuous_eval (F := C(K, ℝ))).comp_aestronglyMeasurable
      ((hF.aestronglyMeasurable.comp_measurePreserving hm).prodMk
        measurable_snd.aestronglyMeasurable)
  · exact ae_of_all _ fun z => (F z.1).norm_coe_le_norm z.2

/-- A uniform-in-the-joining error estimate in the base `L¹` norm. -/
theorem dist_integral_eval_le {ν : Measure (X × K)} {P : Measure X}
    (hm : MeasurePreserving Prod.fst ν P) {F G : X → C(K, ℝ)}
    (hF : Integrable F P) (hG : Integrable G P) :
    dist (∫ z, F z.1 z.2 ∂ν) (∫ z, G z.1 z.2 ∂ν) ≤ ∫ x, ‖F x - G x‖ ∂P := by
  have hD : Integrable (fun x => ‖F x - G x‖) P := (hF.sub hG).norm
  rw [dist_eq_norm, ← integral_sub (integrable_eval_of_fst hm hF) (integrable_eval_of_fst hm hG)]
  calc
    _ ≤ ∫ z, ‖F z.1 - G z.1‖ ∂ν := norm_integral_le_of_norm_le
      (hm.integrable_comp_of_integrable hD) (ae_of_all _ fun z =>
        (F z.1 - G z.1).norm_coe_le_norm z.2)
    _ = _ := by
      rw [← hm.map_eq] at hD ⊢
      exact (integral_map hm.measurable.aemeasurable hD.aestronglyMeasurable).symm

omit [MeasurableSpace K] [BorelSpace K] in
/-- A continuous field on a compact metrizable mark space is strongly measurable
almost everywhere as a `C(K,ℝ)`-valued function as soon as each evaluation is measurable
a.e. Countably many evaluations on a dense set give a Borel embedding of `C(K,ℝ)`. -/
theorem aestronglyMeasurable_of_eval {P : Measure X} {F : X → C(K, ℝ)}
    (hF : ∀ k, AEMeasurable (fun x => F x k) P) : AEStronglyMeasurable F P := by
  let : MeasurableSpace C(K, ℝ) := borel _
  let : BorelSpace C(K, ℝ) := ⟨rfl⟩
  obtain ⟨D, hcount, hdense⟩ := exists_countable_dense K
  have : Countable D := hcount.to_subtype
  let E : C(K, ℝ) → D → ℝ := fun g i => g i
  have hc : Continuous E := continuous_pi fun i => continuous_eval_const (i : K)
  have hinj : Function.Injective E := by
    intro f g he
    exact DFunLike.coe_injective <| Continuous.ext_on hdense f.continuous g.continuous
      (fun k hk => congrFun he ⟨k, hk⟩)
  exact ((hc.measurableEmbedding hinj).aemeasurable_comp_iff.mp
    (aemeasurable_pi_lambda _ fun k => hF k)).aestronglyMeasurable

variable [TopologicalSpace X] [MetrizableSpace X] [BorelSpace X]
variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {p : ι → ProbabilityMeasure (X × K)} {μ : ProbabilityMeasure (X × K)} {P : ProbabilityMeasure X}

/-- Compactness of the entire fixed-marginal fiber, provided the one base law is tight.
The second marginals are uniformly tight simply because `K` is compact. -/
theorem isCompact_fixed_fst (P : ProbabilityMeasure X) (hP : IsTightMeasureSet {(P : Measure X)}) :
    IsCompact {ν : ProbabilityMeasure (X × K) | ν.map measurable_fst.aemeasurable = P} := by
  have hclosed : IsClosed {ν : ProbabilityMeasure (X × K) | ν.map measurable_fst.aemeasurable = P} :=
    isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
  rw [← hclosed.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk _ IsTightMeasureSet.of_compactSpace
  apply hP.subset
  rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
  exact congrArg ProbabilityMeasure.toMeasure hν

omit [MetrizableSpace X] in
/-- In particular *any* sequence of such laws on a Polish base has a weakly convergent
subsequence with the specified marginal. No tightness assumption on the sequence is needed. -/
theorem exists_subseq_fixed_fst [PolishSpace X] (q : ℕ → ProbabilityMeasure (X × K))
    (hP : ∀ n, (q n).map measurable_fst.aemeasurable = P) :
    ∃ (ν : ProbabilityMeasure (X × K)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => q (φ n)) atTop (𝓝 ν) ∧ ν.map measurable_fst.aemeasurable = P := by
  obtain ⟨ν, hν, φ, hφ, ht⟩ := (isCompact_fixed_fst P isTightMeasureSet_singleton).tendsto_subseq (x := q) hP
  exact ⟨ν, φ, hφ, ht, hν⟩

/-- The weak limit automatically has the same marginal. -/
theorem map_fst_limit (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P) :
    μ.map measurable_fst.aemeasurable = P := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous p μ hp continuous_fst
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hP i).symm))

/-- Weak convergence on the space of joint probability laws with fixed first marginal
implies convergence against every integrable `C(K,ℝ)`-valued test on the base. -/
theorem tendsto_integral_eval (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P)
    {F : X → C(K, ℝ)} (hF : Integrable F (P : Measure X)) :
    Tendsto (fun i => ∫ z, F z.1 z.2 ∂(p i : Measure (X × K))) l
      (𝓝 (∫ z, F z.1 z.2 ∂(μ : Measure (X × K)))) := by
  have hμ : MeasurePreserving Prod.fst (μ : Measure (X × K)) (P : Measure X) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (map_fst_limit hp hP)⟩
  have hi (i) : MeasurePreserving Prod.fst (p i : Measure (X × K)) (P : Measure X) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (hP i)⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨G, hFG, hG⟩ := hF.exists_boundedContinuous_integral_sub_le (show 0 < ε / 3 by linarith)
  let g : (X × K) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => G z.1 z.2) ((G.continuous.comp continuous_fst).eval continuous_snd) ‖G‖
    (fun z => ((G z.1).norm_coe_le_norm z.2).trans (G.norm_coe_le_norm z.1))
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp g
  filter_upwards [Metric.tendsto_nhds.mp hg (ε / 3) (by linarith)] with i hit
  have e₁ := (dist_integral_eval_le (hi i) hF hG).trans hFG
  have e₂ := (dist_integral_eval_le hμ hF hG).trans hFG
  rw [dist_comm] at e₂
  exact (dist_triangle4 _ (∫ z, g z ∂(p i : Measure (X × K)))
      (∫ z, g z ∂(μ : Measure (X × K))) _).trans_lt (by change _ + _ + _ < ε; dsimp [g] at *; linarith)

/-- An arbitrary integrable base weight times a continuous mark test. -/
theorem tendsto_integral_mul_mark (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P)
    {a : X → ℝ} (ha : Integrable a (P : Measure X)) (ψ : C(K, ℝ)) :
    Tendsto (fun i => ∫ z, a z.1 * ψ z.2 ∂(p i : Measure (X × K))) l
      (𝓝 (∫ z, a z.1 * ψ z.2 ∂(μ : Measure (X × K)))) :=
  tendsto_integral_eval hp hP (ha.smul_const ψ)

/-- Stable convergence for a Borel event of the base, with no null-boundary condition. -/
theorem tendsto_setIntegral_mark (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P)
    {B : Set X} (hB : MeasurableSet B) (ψ : C(K, ℝ)) :
    Tendsto (fun i => ∫ z in Prod.fst ⁻¹' B, ψ z.2 ∂(p i : Measure (X × K))) l
      (𝓝 (∫ z in Prod.fst ⁻¹' B, ψ z.2 ∂(μ : Measure (X × K)))) := by
  have ht := tendsto_integral_eval hp hP ((integrable_const ψ).indicator hB)
  have heq : (fun z : X × K => (B.indicator (fun _ => ψ) z.1) z.2) =
      (Prod.fst ⁻¹' B).indicator (fun z : X × K => ψ z.2) := by
    funext z
    by_cases hz : z.1 ∈ B <;> simp [Set.indicator, hz]
  simpa only [heq, integral_indicator (measurable_fst hB)] using ht

/-- An unbundled stable test: measurable in the base at each mark, continuous in the
mark for `P`-almost every base, and dominated by a single integrable base envelope.
In particular the test itself need not be bounded. -/
theorem tendsto_integral_of_fiber_continuous (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P) {f : X × K → ℝ}
    (hx : ∀ k, AEMeasurable (fun x => f (x, k)) (P : Measure X))
    (hk : ∀ᵐ x ∂(P : Measure X), Continuous (fun k => f (x, k))) {b : X → ℝ}
    (hb : Integrable b (P : Measure X)) (hfb : ∀ᵐ x ∂(P : Measure X), ∀ k, ‖f (x, k)‖ ≤ b x) :
    Tendsto (fun i => ∫ z, f z ∂(p i : Measure (X × K))) l (𝓝 (∫ z, f z ∂(μ : Measure (X × K)))) := by
  let F : X → C(K, ℝ) := fun x => ContinuousMap.mkD (fun k => f (x, k)) 0
  have he : ∀ᵐ x ∂(P : Measure X), ∀ k, F x k = f (x, k) :=
    hk.mono fun x h k => ContinuousMap.mkD_apply_of_continuous h
  have hF : Integrable F (P : Measure X) :=
    ⟨aestronglyMeasurable_of_eval (fun k => (hx k).congr (he.mono fun x h => (h k).symm)),
     ContinuousMap.hasFiniteIntegral_of_bound F b hb.hasFiniteIntegral <|
       (he.and hfb).mono fun x ⟨h₁, h₂⟩ k => (h₁ k) ▸ (h₂ k)⟩
  have eq_int (ν : ProbabilityMeasure (X × K)) (hν : ν.map measurable_fst.aemeasurable = P) :
      (∫ z, F z.1 z.2 ∂(ν : Measure (X × K))) = ∫ z, f z ∂(ν : Measure (X × K)) := by
    have hm : MeasurePreserving Prod.fst (ν : Measure (X × K)) (P : Measure X) :=
      ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hν⟩
    exact integral_congr_ae ((hm.quasiMeasurePreserving.ae he).mono fun z hz => hz z.2)
  rw [← eq_int μ (map_fst_limit hp hP)]
  exact (tendsto_integral_eval hp hP hF).congr (fun i => eq_int (p i) (hP i))

/-- The probabilities of a measurable event with clopen mark fibers converge, even if
its joint topological boundary has positive measure. -/
theorem tendsto_measure_of_clopen_fibers (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P) {S : Set (X × K)}
    (hS : MeasurableSet S) (hc : ∀ᵐ x ∂(P : Measure X), IsClopen (Prod.mk x ⁻¹' S)) :
    Tendsto (fun i => (p i : Measure (X × K)) S) l (𝓝 ((μ : Measure (X × K)) S)) := by
  classical
  have hm : Measurable (S.indicator (1 : X × K → ℝ)) := measurable_const.indicator hS
  have hcont : ∀ᵐ x ∂(P : Measure X), Continuous (fun k => S.indicator (1 : X × K → ℝ) (x, k)) := by
    filter_upwards [hc] with x hx
    have heq : (fun k => S.indicator (1 : X × K → ℝ) (x, k)) =
        (Prod.mk x ⁻¹' S).indicator (fun _ => (1 : ℝ)) :=
      funext fun _ => (Set.indicator_comp_right (g := (1 : X × K → ℝ)) (Prod.mk x)).symm
    rw [heq]
    exact hx.continuous_indicator continuous_const
  have ht := tendsto_integral_of_fiber_continuous hp hP (f := S.indicator 1)
    (fun k => (hm.comp measurable_prodMk_right).aemeasurable) hcont (integrable_const (1 : ℝ))
    (ae_of_all _ fun x k => by by_cases h : (x, k) ∈ S <;> simp [Set.indicator, h])
  simpa only [Function.comp_def, integral_indicator_one hS, ofReal_measureReal (measure_ne_top _ _)]
    using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht

/-- Countably many forbidden clopen fiber tests may be transferred on one conull set.
For a rank application, `S j` can be the Borel full-rank test at tuple `j` intersected
with the cylinder that all its bits are marked. -/
theorem ae_avoid_of_clopen_fibers (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P) {J : Type*} [Countable J]
    {S : J → Set (X × K)} (hS : ∀ j, MeasurableSet (S j))
    (hc : ∀ j, ∀ᵐ x ∂(P : Measure X), IsClopen (Prod.mk x ⁻¹' S j))
    (hz : ∀ j, ∃ᶠ i in l, (p i : Measure (X × K)) (S j) = 0) :
    ∀ᵐ z ∂(μ : Measure (X × K)), ∀ j, z ∉ S j := by
  refine ae_all_iff.mpr fun j => measure_eq_zero_iff_ae_notMem.mp ?_
  exact tendsto_nhds_unique_of_frequently_eq
    (tendsto_measure_of_clopen_fibers hp hP (hS j) (hc j)) tendsto_const_nhds (hz j)

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- Relative continuous mapping theorem. `T` can be discontinuous everywhere on the
product: its continuity is only required along the marks, for almost every base. -/
theorem tendsto_map_of_ae_fiber_continuous (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P) {T : X × K → Y} (hT : Measurable T)
    (hc : ∀ᵐ x ∂(P : Measure X), Continuous (fun k => T (x, k))) :
    Tendsto (fun i => (p i).map hT.aemeasurable) l (𝓝 (μ.map hT.aemeasurable)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have hmap (ν : ProbabilityMeasure (X × K)) :
      (∫ y, g y ∂(ν.map hT.aemeasurable : Measure Y)) = ∫ z, g (T z) ∂(ν : Measure (X × K)) :=
    integral_map hT.aemeasurable g.continuous.aestronglyMeasurable
  simp only [hmap]
  exact tendsto_integral_of_fiber_continuous hp hP (f := fun z => g (T z))
    (fun k => (g.continuous.measurable.comp (hT.comp measurable_prodMk_right)).aemeasurable)
    (hc.mono fun x h => g.continuous.comp h) (integrable_const ‖g‖)
    (ae_of_all _ fun x k => g.norm_coe_le_norm (T (x, k)))

/-- Strict fiber continuity version convenient for a Borel reindexing cocycle. -/
theorem tendsto_map_of_fiber_continuous (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P) {T : X × K → Y} (hT : Measurable T)
    (hc : ∀ x, Continuous (fun k => T (x, k))) :
    Tendsto (fun i => (p i).map hT.aemeasurable) l (𝓝 (μ.map hT.aemeasurable)) :=
  tendsto_map_of_ae_fiber_continuous hp hP hT (ae_of_all _ hc)

/-- Portmanteau for preimages of closed sets under a Borel, mark-continuous map.
Such preimages need not be closed in the joint topology. -/
theorem limsup_measure_preimage_closed [HasOuterApproxClosed Y] (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P) {T : X × K → Y} (hT : Measurable T)
    (hc : ∀ᵐ x ∂(P : Measure X), Continuous (fun k => T (x, k))) {C : Set Y} (hC : IsClosed C) :
    l.limsup (fun i => (p i : Measure (X × K)) (T ⁻¹' C)) ≤ (μ : Measure (X × K)) (T ⁻¹' C) := by
  simpa only [ProbabilityMeasure.map_apply' _ _ hC.measurableSet] using
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (tendsto_map_of_ae_fiber_continuous hp hP hT hc) hC

end E101Relative
