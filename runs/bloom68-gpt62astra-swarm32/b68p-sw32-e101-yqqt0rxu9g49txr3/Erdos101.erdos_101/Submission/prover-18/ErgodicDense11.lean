import FormalConjecturesUtil

/-!
# From a subgroup component to a full invariant ergodic measure

For orbit-continuous actions, extend invariance by testing against bounded continuous
real functions. This does not require continuity in the configuration variable. The
sequential-space hypothesis on the parameter in the dominated convergence argument
includes all metrizable groups, in particular the real plane. There are also versions
for arbitrary parameter spaces given weak continuity, or joint continuity and regularity of the
finite measure.

For **jointly measurable** actions of Baire groups there is an independent category
argument on a countable determining class; no Polish realization theorem is used.
If only a lattice, not a dense subgroup, preserves the component, the final sections
construct a new full invariant ergodic probability by fundamental-domain averaging
and give a component-selection theorem for positive tests.
-/

namespace EC11

open MeasureTheory Set Filter Function
open scoped Topology BoundedContinuousFunction ENNReal Pointwise

section InvariantSets

variable {Γ H X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The zero-or-conull part of ergodicity for a family of maps. Invariance is modulo
`μ`, separately for each parameter. Preservation of `μ` is stated separately. -/
def AEActionErgodic (T : H → X → X) (μ : Measure X) : Prop :=
  ∀ ⦃s : Set X⦄, MeasurableSet s → (∀ h, T h ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0

/-- For probabilities, the raw predicate is the usual zero-or-one formulation. -/
theorem aeActionErgodic_iff_zero_one [IsProbabilityMeasure μ] {T : H → X → X} :
    AEActionErgodic T μ ↔ ∀ ⦃s : Set X⦄, MeasurableSet s →
      (∀ h, T h ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ s = 1 :=
  ⟨fun he _ hs hi ↦ (he hs hi).imp_right (prob_compl_eq_zero_iff hs).1,
   fun he _ hs hi ↦ (he hs hi).imp_right (prob_compl_eq_zero_iff hs).2⟩

/-- All full-action invariant sets are subgroup-invariant. Not even density is needed
here, and the two actions need only agree a.e. for each represented element. -/
theorem aeActionErgodic_of_restriction {S : Γ → X → X} {T : H → X → X} (embed : Γ → H)
    (hact : ∀ g, S g =ᵐ[μ] T (embed g)) (hS : AEActionErgodic S μ) : AEActionErgodic T μ :=
  fun {s} hs hi ↦ hS hs fun g ↦ ((hact g).preimage s).trans (hi (embed g))

/-- Translate the raw hypotheses into mathlib's action class. -/
@[to_additive]
theorem ergodicSMul_of_measurePreserving_of_aeActionErgodic [SMul H X]
    (hp : ∀ h : H, MeasurePreserving (h • · : X → X) μ μ)
    (he : AEActionErgodic (fun (h : H) (x : X) ↦ h • x) μ) : ErgodicSMul H X μ where
  measure_preimage_smul h _ hs := (hp h).measure_preimage hs.nullMeasurableSet
  aeconst_of_forall_preimage_smul_ae_eq hs hi :=
    eventuallyConst_set'.2 ((he hs hi).imp ae_eq_empty.2 ae_eq_univ.2)

/-- The raw zero-one hypothesis can also be supplied by an existing ergodic action class. -/
@[to_additive]
theorem aeActionErgodic_of_ergodicSMul [SMul H X] [ErgodicSMul H X μ] :
    AEActionErgodic (fun (h : H) (x : X) ↦ h • x) μ := fun _ hs hi ↦
  (eventuallyConst_set'.1 (ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hs hi)).imp
    ae_eq_empty.1 ae_eq_univ.1

end InvariantSets

section Dense

variable {Γ H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : H → X → X} {embed : Γ → H}

/-- On an arbitrary parameter space, weak continuity at the level of bounded continuous
tests suffices. No group laws or countability of the dense range are used. -/
theorem measurePreserving_of_denseRange_of_weakContinuous [HasOuterApproxClosed X]
    (hd : DenseRange embed) (hm : ∀ h, Measurable (T h))
    (hw : ∀ f : X →ᵇ ℝ, Continuous fun h ↦ ∫ x, f (T h x) ∂μ)
    (hp : ∀ g, MeasurePreserving (T (embed g)) μ μ) (h : H) : MeasurePreserving (T h) μ μ := by
  refine ⟨hm h, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map (hm h).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  refine hd.induction_on h (isClosed_eq (hw f) continuous_const) fun g ↦ ?_
  calc ∫ x, f (T (embed g) x) ∂μ = ∫ x, f x ∂μ.map (T (embed g)) :=
          (integral_map (hm _).aemeasurable f.continuous.measurable.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂μ := by rw [(hp g).map_eq]

/-- Pointwise continuity along the parameter implies weak continuity of each integral
on a sequential parameter space, by dominated convergence with constant bound `‖f‖`. -/
theorem continuous_integral_orbit [SequentialSpace H] (hm : ∀ h, Measurable (T h))
    (hc : ∀ x, Continuous fun h ↦ T h x) (f : X →ᵇ ℝ) :
    Continuous fun h ↦ ∫ x, f (T h x) ∂μ := by
  apply SeqContinuous.continuous
  intro u h hu
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
  · exact fun n ↦ (f.continuous.measurable.comp (hm (u n))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n ↦ ae_of_all _ fun x ↦ f.norm_coe_le_norm (T (u n) x)
  · exact ae_of_all _ fun x ↦ ((f.continuous.comp (hc x)).tendsto h).comp hu

/-- In particular, a finite Borel measure on a Polish configuration space preserved
on the dense range is preserved for every parameter. -/
theorem measurePreserving_of_denseRange [SequentialSpace H] [HasOuterApproxClosed X]
    (hd : DenseRange embed) (hm : ∀ h, Measurable (T h)) (hc : ∀ x, Continuous fun h ↦ T h x)
    (hp : ∀ g, MeasurePreserving (T (embed g)) μ μ) (h : H) : MeasurePreserving (T h) μ μ :=
  measurePreserving_of_denseRange_of_weakContinuous hd hm (continuous_integral_orbit hm hc) hp h

/-- For a jointly continuous family on a compact configuration space, no sequentiality
or countability condition on `H` is needed. -/
theorem measurePreserving_of_denseRange_compact [CompactSpace X] [HasOuterApproxClosed X]
    (hd : DenseRange embed) (hc : Continuous T.uncurry)
    (hp : ∀ g, MeasurePreserving (T (embed g)) μ μ) (h : H) : MeasurePreserving (T h) μ μ := by
  refine measurePreserving_of_denseRange_of_weakContinuous hd
    (fun t ↦ (hc.comp (Continuous.prodMk_right t)).measurable) (fun f ↦ ?_) hp h
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (k := (univ : Set X)) isCompact_univ
    (f.continuous.comp hc).continuousOn (by simp)

/-- For arbitrary parameter spaces, joint continuity suffices also in the noncompact
case when the finite measure is outer regular and inner regular by compacts (as on
Polish spaces). A compact subset of the preimage of an open set stays in the preimage
for nearby parameters, so its measure is bounded using a represented element. -/
theorem measurePreserving_of_denseRange_joint [μ.InnerRegularCompactLTTop] [μ.OuterRegular]
    (hd : DenseRange embed) (hc : Continuous T.uncurry)
    (hp : ∀ g, MeasurePreserving (T (embed g)) μ μ) (h : H) : MeasurePreserving (T h) μ μ := by
  let F : C(H × X, X) := ⟨T.uncurry, hc⟩
  have hm : Measurable (T h) := (F.curry h).continuous.measurable
  have hopen (U : Set X) (hU : IsOpen U) : μ.map (T h) U ≤ μ U := by
    rw [Measure.map_apply hm hU.measurableSet,
      (hm hU.measurableSet).measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
    refine iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hK ↦ ?_
    have ho : IsOpen {a : H | MapsTo (T a) K U} :=
      ContinuousMap.continuous_compactOpen.1 F.curry.continuous K hK U hU
    obtain ⟨g, hg⟩ := hd.exists_mem_open ho ⟨h, hKU⟩
    exact (measure_mono (μ := μ) hg).trans_eq
      ((hp g).measure_preimage hU.measurableSet.nullMeasurableSet)
  refine ⟨hm, Measure.eq_of_le_of_measure_univ_eq (fun s ↦ ?_) (by simp [Measure.map_apply hm])⟩
  rw [s.measure_eq_iInf_isOpen μ]
  exact le_iInf fun U ↦ le_iInf fun hsU ↦ le_iInf fun hU ↦ (measure_mono hsU).trans (hopen U hU)

/-- Package the result for a component already known to be p.m.p. and ergodic for `S`.
The same component (hence every one of its test values) works for `T`. -/
theorem pmp_ergodic_of_denseRange [SequentialSpace H] [HasOuterApproxClosed X]
    (hd : DenseRange embed) (hm : ∀ h, Measurable (T h)) (hc : ∀ x, Continuous fun h ↦ T h x)
    {S : Γ → X → X} (hact : ∀ g, S g =ᵐ[μ] T (embed g))
    (hp : ∀ g, MeasurePreserving (S g) μ μ) (he : AEActionErgodic S μ) :
    (∀ h, MeasurePreserving (T h) μ μ) ∧ AEActionErgodic T μ :=
  ⟨measurePreserving_of_denseRange hd hm hc fun g ↦
      ⟨hm _, (Measure.map_congr (hact g).symm).trans (hp g).map_eq⟩,
    aeActionErgodic_of_restriction embed hact he⟩

/-- Rational coordinate translations as a dense family in the real plane. -/
theorem denseRange_ratPlane : DenseRange (Prod.map (fun q : ℚ ↦ (q : ℝ)) (fun q : ℚ ↦ (q : ℝ))) :=
  Rat.denseRange_cast.prodMap Rat.denseRange_cast

/-- Ready-to-use `ℚ²` to `ℝ²` bridge for Borel configurations with Polish topology. -/
theorem pmp_ergodic_realPlane [PolishSpace X] {A : (ℝ × ℝ) → X → X}
    (hm : ∀ t, Measurable (A t)) (hc : ∀ x, Continuous fun t ↦ A t x)
    {S : (ℚ × ℚ) → X → X} (hact : ∀ q, S q =ᵐ[μ] A (q.1, q.2))
    (hp : ∀ q, MeasurePreserving (S q) μ μ) (he : AEActionErgodic S μ) :
    (∀ t, MeasurePreserving (A t) μ μ) ∧ AEActionErgodic A μ :=
  pmp_ergodic_of_denseRange denseRange_ratPlane hm hc hact hp he

end Dense

section Borel

open MeasurableSpace

variable {Γ H X : Type*} [Countable Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] {embed : Γ → H}

/-- A Borel observable invariant under a countable dense family of right translations
is constant off a meagre set, provided its target has countably many separating tests. -/
@[to_additive]
private theorem exists_residualEq_const_of_dense_mul_right {Y : Type*} [MeasurableSpace Y]
    [CountablySeparated Y] [Nonempty Y] (hd : DenseRange embed) {f : H → Y} (hf : Measurable f)
    (hi : ∀ a g, f (a * embed g) = f a) : ∃ y, f =ᵇ Function.const H y := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro s hs
  obtain ⟨u, hu, heq⟩ := (hf hs).residualEq_isOpen
  by_cases hne : u.Nonempty
  · left
    have hh (g : Γ) : ∀ᵇ a : H, f (a * embed g) ∈ s ↔ a * embed g ∈ u :=
      (tendsto_residual_of_isOpenMap (continuous_mul_const _) (isOpenMap_mul_right _)).eventually
        heq.mem_iff
    filter_upwards [eventually_countable_forall.2 hh] with a ha
    have hd' : DenseRange (fun g ↦ a * embed g) :=
      (Homeomorph.mulLeft a).surjective.denseRange.comp hd (Homeomorph.mulLeft a).continuous
    obtain ⟨g, hg⟩ := hd'.exists_mem_open hu hne
    simpa only [hi] using (ha g).2 hg
  · right
    filter_upwards [heq.mem_iff] with a ha hs'
    exact hne ⟨a, ha.1 hs'⟩

/-- Direct Borel bridge, without changing the component or realizing the action as a
continuous action. The coordinates of the pushforward law on a countable determining
class are Borel in `h` and invariant under dense right translates. Their vector is
constant on a residual set. Compare it at `a` and `a*h` there, then cancel `T a`.
Unlike the dominated-convergence theorem, this uses the identity and group action laws. -/
@[to_additive]
theorem measurePreserving_of_denseRange_measurable_mul [BaireSpace H]
    [mX : MeasurableSpace X] [CountablyGenerated X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : H → X → X} (hd : DenseRange embed) (hm : Measurable T.uncurry)
    (h1 : ∀ x, T 1 x = x) (hmul : ∀ a b x, T (a * b) x = T a (T b x))
    (hp : ∀ g, MeasurePreserving (T (embed g)) μ μ) (t : H) : MeasurePreserving (T t) μ μ := by
  let C := generateSetAlgebra (countableGeneratingSet X)
  have hC : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have : Countable C := hC.to_subtype
  have hgen : mX = generateFrom C := by
    dsimp only [C]
    rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  have hCm {s} (hs : s ∈ C) : MeasurableSet s := hgen.ge _ (measurableSet_generateFrom hs)
  let f (a : H) (s : C) := μ (T a ⁻¹' (s : Set X))
  have hf : Measurable f := measurable_pi_lambda _ fun s ↦
    measurable_measure_prodMk_left (hm (hCm s.2))
  have hfun (a b : H) : T (a * b) = T a ∘ T b := funext (hmul a b)
  have hi (a : H) (g : Γ) : f (a * embed g) = f a := by
    funext s
    dsimp only [f]
    rw [hfun]
    exact (hp g).measure_preimage ((hm.of_uncurry_left (hCm s.2)).nullMeasurableSet)
  obtain ⟨k, hk⟩ := exists_residualEq_const_of_dense_mul_right hd hf hi
  have hk' : ∀ᵇ a, f (a * t) = k :=
    (tendsto_residual_of_isOpenMap (continuous_mul_const t) (isOpenMap_mul_right t)).eventually hk
  obtain ⟨a, ha, hat⟩ := (dense_of_mem_residual (hk.and hk')).nonempty
  have heq : μ.map (T (a * t)) = μ.map (T a) := by
    apply ext_of_generate_finite C hgen
      (fun _ hs _ hs' _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem hs hs')
    · intro s hs
      simpa only [Measure.map_apply hm.of_uncurry_left (hCm hs)] using
        congrFun (hat.trans ha.symm) ⟨s, hs⟩
    · simp only [Measure.map_apply hm.of_uncurry_left MeasurableSet.univ, preimage_univ]
  have hmap (b c : H) : μ.map (T (b * c)) = (μ.map (T c)).map (T b) := by
    rw [Measure.map_map hm.of_uncurry_left hm.of_uncurry_left, hfun]
  refine ⟨hm.of_uncurry_left, ?_⟩
  calc μ.map (T t) = μ.map (T (a⁻¹ * (a * t))) := by rw [inv_mul_cancel_left]
    _ = (μ.map (T (a * t))).map (T a⁻¹) := hmap _ _
    _ = (μ.map (T a)).map (T a⁻¹) := by rw [heq]
    _ = μ.map (T (a⁻¹ * a)) := (hmap _ _).symm
    _ = μ := by rw [inv_mul_cancel, show T 1 = id from funext h1, Measure.map_id]

/-- For a jointly Borel action on a countably generated measurable space, the *same*
`ℚ²`-component is `ℝ²`-stationary and ergodic. No topology on `X` is required. -/
theorem pmp_ergodic_realPlane_borel [MeasurableSpace X] [CountablyGenerated X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : (ℝ × ℝ) → X → X} (hm : Measurable T.uncurry)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a + b) x = T a (T b x))
    (hp : ∀ q : ℚ × ℚ, MeasurePreserving (T (q.1, q.2)) μ μ)
    (he : AEActionErgodic (fun q : ℚ × ℚ ↦ T (q.1, q.2)) μ) :
    (∀ t, MeasurePreserving (T t) μ μ) ∧ AEActionErgodic T μ :=
  ⟨measurePreserving_of_denseRange_measurable_add denseRange_ratPlane hm h0 hadd hp,
    aeActionErgodic_of_restriction (fun q : ℚ × ℚ ↦ ((q.1 : ℝ), (q.2 : ℝ))) (fun _ ↦ .rfl) he⟩

end Borel

section Average

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

/-- Law of `T a x` for independent `a ∼ ρ` and `x ∼ ν`. In lattice averaging `ρ` is
Haar measure restricted to a fundamental domain of mass one. -/
noncomputable def orbitAverage (T : H → X → X) (ρ : Measure H) (ν : Measure X) : Measure X :=
  (ρ.prod ν).map T.uncurry

variable {T : H → X → X} {ρ : Measure H} {ν : Measure X}

/-- Averaged evaluation of a measurable test set. -/
theorem orbitAverage_apply [SFinite ν] (hm : Measurable T.uncurry) {s : Set X}
    (hs : MeasurableSet s) : orbitAverage T ρ ν s = ∫⁻ a, ν (T a ⁻¹' s) ∂ρ := by
  rw [orbitAverage, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  rfl

/-- The exact positivity criterion: the translates with positive component mass
must occupy positive parameter measure, not just include the identity. -/
theorem orbitAverage_pos_iff [SFinite ν] (hm : Measurable T.uncurry) {s : Set X}
    (hs : MeasurableSet s) : 0 < orbitAverage T ρ ν s ↔ 0 < ρ {a | 0 < ν (T a ⁻¹' s)} := by
  rw [orbitAverage_apply hm hs, lintegral_pos_iff_support]
  · simp only [support, ne_eq, pos_iff_ne_zero]
  · exact measurable_measure_prodMk_left (hm hs)

theorem isProbabilityMeasure_orbitAverage [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hm : Measurable T.uncurry) : IsProbabilityMeasure (orbitAverage T ρ ν) :=
  Measure.isProbabilityMeasure_map hm.aemeasurable

/-- Averaging a measure which is already stationary does not change it. -/
theorem orbitAverage_eq_self [IsProbabilityMeasure ρ] [SFinite ν] (hm : Measurable T.uncurry)
    (hp : ∀ a, MeasurePreserving (T a) ν ν) : orbitAverage T ρ ν = ν := by
  ext s hs
  simp [orbitAverage_apply hm hs, fun a ↦ (hp a).measure_preimage hs.nullMeasurableSet]

/-- Equivalently, integrate the test averaged over shifts against the original component.
This is often the right test to use when *selecting* a component. -/
theorem lintegral_orbitAverage [SFinite ρ] [SFinite ν] (hm : Measurable T.uncurry)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂orbitAverage T ρ ν = ∫⁻ x, ∫⁻ a, f (T a x) ∂ρ ∂ν := by
  rw [orbitAverage, lintegral_map hf hm]
  exact lintegral_prod_symm _ (hf.comp hm).aemeasurable

end Average

section Lattice

variable {Γ H X : Type*} [AddCommGroup H] [MeasurableSpace H] [MeasurableAdd₂ H]
  [MeasurableSpace X] {T : H → X → X} {η : Measure H} [η.IsAddLeftInvariant] {ν : Measure X}

/-- For a jointly measurable additive action, averaging a lattice-invariant measure over
a fundamental domain is invariant under *every* translation. The Haar measure `η` can
be scaled to make the domain have mass one. No topology on `X` is needed. -/
theorem measurePreserving_orbitAverage_fundamentalDomain [SFinite ν]
    {L : AddSubgroup H} [Countable L] {D : Set H} (hD : IsAddFundamentalDomain L D η)
    (hm : Measurable T.uncurry) (hadd : ∀ a b x, T (a + b) x = T a (T b x))
    (hp : ∀ g : L, MeasurePreserving (T g) ν ν) (h : H) :
    MeasurePreserving (T h) (orbitAverage T (η.restrict D) ν) (orbitAverage T (η.restrict D) ν) := by
  refine ⟨hm.of_uncurry_left, ?_⟩
  ext s hs
  let k (a : H) := ν (T a ⁻¹' s)
  have hcomp (a b : H) : T (a + b) = T a ∘ T b := funext (hadd a b)
  have hper (g : L) (a : H) : k (g +ᵥ a) = k a := by
    change ν (T ((g : H) + a) ⁻¹' s) = ν (T a ⁻¹' s)
    rw [add_comm, hcomp]
    exact (hp g).measure_preimage ((hm.of_uncurry_left hs).nullMeasurableSet)
  rw [Measure.map_apply hm.of_uncurry_left hs, orbitAverage_apply hm (hm.of_uncurry_left hs),
    orbitAverage_apply hm hs]
  calc
    _ = ∫⁻ a in D, k (h + a) ∂η := by simp only [k, hcomp, preimage_comp]
    _ = ∫⁻ a in h +ᵥ D, k a ∂η := (measurePreserving_vadd h η).setLIntegral_comp_emb
          (measurableEmbedding_const_vadd h) k D
    _ = _ := (hD.vadd_of_comm h).setLIntegral_eq hD k hper

/-- Averaging promotes subgroup ergodicity to the full zero-one law. If `s` is invariant
a.e. for the averaged law, each fixed translation preserves its pullback for almost all
shifts. Countability handles the lattice; Fubini with Haar measure makes the mass of
the shifted test essentially constant. One must not substitute a particular shift into
an a.e. statement. This part works for any probability shift law `ρ ≪ η`. -/
theorem aeActionErgodic_orbitAverage [SFinite η] [Countable Γ] [IsProbabilityMeasure ν]
    {ρ : Measure H} [IsProbabilityMeasure ρ] (hρ : ρ ≪ η) (embed : Γ → H)
    (hm : Measurable T.uncurry) (hadd : ∀ a b x, T (a + b) x = T a (T b x))
    (he : AEActionErgodic (fun g ↦ T (embed g)) ν) : AEActionErgodic T (orbitAverage T ρ ν) := by
  intro s hs hi
  let p (a : H) := ν (T a ⁻¹' s)
  have hp : Measurable p := measurable_measure_prodMk_left (hm hs)
  have hi' (b : H) : ∀ᵐ a ∂ρ, T (b + a) ⁻¹' s =ᵐ[ν] T a ⁻¹' s := by
    have hmap : MeasurePreserving T.uncurry (ρ.prod ν) (orbitAverage T ρ ν) := ⟨hm, rfl⟩
    have h := Measure.ae_ae_of_ae_prod (hmap.quasiMeasurePreserving.ae (hi b).mem_iff)
    filter_upwards [h] with a ha
    filter_upwards [ha] with x hx
    change (T (b + a) x ∈ s) = (T a x ∈ s)
    rw [hadd]
    exact propext hx
  have hlattice : ∀ᵐ a ∂ρ, ∀ g, T (embed g) ⁻¹' (T a ⁻¹' s) =ᵐ[ν] T a ⁻¹' s := by
    refine ae_all_iff.2 fun g ↦ ?_
    filter_upwards [hi' (embed g)] with a ha
    simpa only [add_comm (embed g) a, show T (a + embed g) = T a ∘ T (embed g) from
      funext (hadd a (embed g)), preimage_comp] using ha
  have hshift : ∀ᵐ b ∂η, ∀ᵐ a ∂ρ, p (b + a) = p a :=
    ae_of_all _ fun b ↦ (hi' b).mono fun _ h ↦ measure_congr h
  have hset : MeasurableSet {z : H × H | p (z.1 + z.2) = p z.2} :=
    measurableSet_eq_fun (hp.comp (measurable_fst.add measurable_snd)) (hp.comp measurable_snd)
  obtain ⟨a, ha, hb⟩ := (hlattice.and ((Measure.ae_ae_comm hset).1 hshift)).exists
  have hconst : ∀ᵐ b ∂η, p b = p a := by
    simpa [add_assoc] using (measurePreserving_add_right η (-a)).quasiMeasurePreserving.ae hb
  have hmass : orbitAverage T ρ ν s = p a := by
    rw [orbitAverage_apply hm hs]
    calc ∫⁻ b, p b ∂ρ = ∫⁻ _ : H, p a ∂ρ := lintegral_congr_ae (hconst.filter_mono hρ.ae_le)
      _ = _ := by simp
  rcases he (hm.of_uncurry_left hs) ha with hz | ho
  · exact Or.inl (hmass.trans hz)
  · let := isProbabilityMeasure_orbitAverage (ρ := ρ) (ν := ν) hm
    exact Or.inr ((prob_compl_eq_zero_iff hs).2
      (hmass.trans ((prob_compl_eq_zero_iff (hm.of_uncurry_left hs)).1 ho)))

/-- Averaging a p.m.p. ergodic lattice component over a unit-mass fundamental domain
gives a full p.m.p. ergodic probability. -/
theorem pmp_ergodic_latticeAverage [SFinite η] [IsProbabilityMeasure ν] {L : AddSubgroup H}
    [Countable L] {D : Set H} (hD : IsAddFundamentalDomain L D η) (hvol : η D = 1)
    (hm : Measurable T.uncurry) (hadd : ∀ a b x, T (a + b) x = T a (T b x))
    (hp : ∀ g : L, MeasurePreserving (T g) ν ν) (he : AEActionErgodic (fun g : L ↦ T g) ν) :
    let μ := orbitAverage T (η.restrict D) ν
    IsProbabilityMeasure μ ∧ (∀ h, MeasurePreserving (T h) μ μ) ∧ AEActionErgodic T μ := by
  let : IsProbabilityMeasure (η.restrict D) := ⟨(Measure.restrict_apply_univ D).trans hvol⟩
  exact ⟨isProbabilityMeasure_orbitAverage hm,
    measurePreserving_orbitAverage_fundamentalDomain hD hm hadd hp,
    aeActionErgodic_orbitAverage Measure.restrict_le_self.absolutelyContinuous
      (L.subtype : L → H) hm hadd he⟩

end Lattice

section UnitSquare

/-- The standard half-open unit square in `ℝ × ℝ`. -/
def halfOpenUnitSquare : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

/-- The coordinate inclusion `ℤ² → ℝ²`. -/
noncomputable def intPlaneHom : (ℤ × ℤ) →+ (ℝ × ℝ) :=
  (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

private theorem cast_add_mem_Ico (n : ℤ) (x : ℝ) :
    (n : ℝ) + x ∈ Ico (0 : ℝ) 1 ↔ n = -⌊x⌋ := by
  rw [← Int.floor_eq_zero_iff, Int.floor_intCast_add]
  omega

/-- Translation by the standard integer lattice tiles the real plane by this square. -/
theorem isAddFundamentalDomain_halfOpenUnitSquare :
    IsAddFundamentalDomain intPlaneHom.range halfOpenUnitSquare (volume : Measure (ℝ × ℝ)) := by
  refine .mk' ((measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet) fun x ↦ ?_
  let n : ℤ × ℤ := (-⌊x.1⌋, -⌊x.2⌋)
  refine ⟨⟨intPlaneHom n, n, rfl⟩, ?_, ?_⟩
  · exact ⟨(cast_add_mem_Ico _ _).2 rfl, (cast_add_mem_Ico _ _).2 rfl⟩
  · rintro ⟨_, m, rfl⟩ hm
    apply Subtype.ext
    apply congrArg intPlaneHom
    exact Prod.ext ((cast_add_mem_Ico _ _).1 hm.1) ((cast_add_mem_Ico _ _).1 hm.2)

/-- Lebesgue measure already gives this fundamental domain mass one. -/
theorem volume_halfOpenUnitSquare : volume halfOpenUnitSquare = 1 := by
  rw [halfOpenUnitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  simp

/-- Jointly Borel `ℝ²`-action: average a `ℤ²`-ergodic component over `[0,1)²`.
The theorem gives a probability, full stationarity, and the a.e.-invariant-set zero-one law. -/
theorem pmp_ergodic_unitSquareAverage {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {T : (ℝ × ℝ) → X → X} (hm : Measurable T.uncurry)
    (hadd : ∀ a b x, T (a + b) x = T a (T b x))
    (hp : ∀ z : ℤ × ℤ, MeasurePreserving (T (z.1, z.2)) ν ν)
    (he : AEActionErgodic (fun z : ℤ × ℤ ↦ T (z.1, z.2)) ν) :
    let μ := orbitAverage T (volume.restrict halfOpenUnitSquare) ν
    IsProbabilityMeasure μ ∧ (∀ h, MeasurePreserving (T h) μ μ) ∧ AEActionErgodic T μ := by
  have : Countable intPlaneHom.range := Set.rangeFactorization_surjective.countable
  apply pmp_ergodic_latticeAverage isAddFundamentalDomain_halfOpenUnitSquare volume_halfOpenUnitSquare
    hm hadd
  · rintro ⟨_, z, rfl⟩
    exact hp z
  · exact aeActionErgodic_of_restriction intPlaneHom.rangeRestrict (fun _ ↦ .rfl) he

end UnitSquare

section PositiveTest

open ProbabilityTheory
open scoped ProbabilityTheory
variable {Ω H X : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] (K : Kernel Ω X) [IsMarkovKernel K]
  {T : H → X → X} {ρ : Measure H} [IsProbabilityMeasure ρ]

/-- If a stationary law is a mixture of components, averaging the components over
shifts preserves the expectation of each nonnegative measurable test in the mixture. -/
theorem lintegral_orbitAverage_components (hm : Measurable T.uncurry)
    (hp : ∀ a, MeasurePreserving (T a) (K ∘ₘ P) (K ∘ₘ P)) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ y, f y ∂orbitAverage T ρ (K ω) ∂P) = ∫⁻ y, f y ∂(K ∘ₘ P) := by
  have hs : Measurable fun x ↦ ∫⁻ a, f (T a x) ∂ρ := (hf.comp hm).lintegral_prod_left'
  simp_rw [lintegral_orbitAverage hm hf]
  rw [← Measure.lintegral_bind K.aemeasurable hs.aemeasurable,
    ← lintegral_orbitAverage hm hf, orbitAverage_eq_self hm hp]

/-- Select an a.e.-good component whose *averaged* test beats the given threshold.
In particular use `c = 0` to maintain a positive test; positivity on an arbitrarily
chosen, unaveraged component alone would not suffice. -/
theorem exists_component_lt_lintegral_orbitAverage (hm : Measurable T.uncurry)
    (hp : ∀ a, MeasurePreserving (T a) (K ∘ₘ P) (K ∘ₘ P)) {f : X → ℝ≥0∞} (hf : Measurable f)
    {Good : Ω → Prop} (hgood : ∀ᵐ ω ∂P, Good ω) {c : ℝ≥0∞} (ht : c < ∫⁻ y, f y ∂(K ∘ₘ P)) :
    ∃ ω, Good ω ∧ c < ∫⁻ y, f y ∂orbitAverage T ρ (K ω) := by
  by_contra hn
  have hle : ∀ᵐ ω ∂P, (∫⁻ y, f y ∂orbitAverage T ρ (K ω)) ≤ c := by
    filter_upwards [hgood] with ω hω
    exact not_lt.1 fun h ↦ hn ⟨ω, hω, h⟩
  apply ht.not_ge
  rw [← lintegral_orbitAverage_components (ρ := ρ) K hm hp hf]
  calc _ ≤ ∫⁻ _ : Ω, c ∂P := lintegral_mono_ae hle
       _ = c := by simp

/-- End-to-end form for the plane. From a stationary mixture of a.e. lattice-ergodic
p.m.p. components, select one whose square average is a full ergodic probability and
retains a given strict lower bound on a nonnegative measurable test. -/
theorem exists_ergodic_unitSquareAverage_lt_lintegral {A : (ℝ × ℝ) → X → X}
    (hm : Measurable A.uncurry) (hadd : ∀ a b x, A (a + b) x = A a (A b x))
    (hp : ∀ a, MeasurePreserving (A a) (K ∘ₘ P) (K ∘ₘ P))
    (hcomp : ∀ᵐ ω ∂P, (∀ z : ℤ × ℤ, MeasurePreserving (A (z.1, z.2)) (K ω) (K ω)) ∧
      AEActionErgodic (fun z : ℤ × ℤ ↦ A (z.1, z.2)) (K ω))
    {f : X → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞} (ht : c < ∫⁻ y, f y ∂(K ∘ₘ P)) :
    ∃ ω, let μ := orbitAverage A (volume.restrict halfOpenUnitSquare) (K ω)
         IsProbabilityMeasure μ ∧ (∀ a, MeasurePreserving (A a) μ μ) ∧ AEActionErgodic A μ ∧
           c < ∫⁻ y, f y ∂μ := by
  let ρ := (volume : Measure (ℝ × ℝ)).restrict halfOpenUnitSquare
  have : IsProbabilityMeasure ρ :=
    ⟨(Measure.restrict_apply_univ halfOpenUnitSquare).trans volume_halfOpenUnitSquare⟩
  obtain ⟨ω, ⟨hωp, hωe⟩, hωt⟩ := exists_component_lt_lintegral_orbitAverage (ρ := ρ)
    K hm hp hf hcomp ht
  obtain ⟨hprob, hpres, herg⟩ := pmp_ergodic_unitSquareAverage hm hadd hωp hωe
  exact ⟨ω, hprob, hpres, herg, hωt⟩

end PositiveTest

end EC11
