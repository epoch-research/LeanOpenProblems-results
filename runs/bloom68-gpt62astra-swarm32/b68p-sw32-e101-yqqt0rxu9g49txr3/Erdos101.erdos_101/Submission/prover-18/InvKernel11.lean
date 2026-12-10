import FormalConjecturesUtil

/-!
# The invariant conditional kernel

A countable family of measure-preserving transformations preserves almost every conditional
measure given its invariant σ-algebra. Invariant observables are pinned under these measures.
-/

namespace EC11

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped MeasureTheory ProbabilityTheory ENNReal

variable {Ω G : Type*} [mΩ : MeasurableSpace Ω]

/-- Ambient measurable sets that are invariant modulo `μ` under each transformation. -/
@[instance_reducible]
def invSigma (T : G → Ω → Ω) (μ : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[mΩ] s ∧ ∀ g, T g ⁻¹' s =ᵐ[μ] s
  measurableSet_empty := by simp
  measurableSet_compl s hs := ⟨hs.1.compl, fun g ↦ (hs.2 g).compl⟩
  measurableSet_iUnion s hs := by
    refine ⟨MeasurableSet.iUnion (fun n ↦ (hs n).1), fun g ↦ ?_⟩
    rw [preimage_iUnion]
    exact Filter.EventuallyEq.countable_iUnion fun n ↦ (hs n).2 g

variable (T : G → Ω → Ω) (μ : Measure Ω)

theorem measurableSet_invSigma_iff {s : Set Ω} :
    MeasurableSet[invSigma T μ] s ↔ MeasurableSet s ∧ ∀ g, T g ⁻¹' s =ᵐ[μ] s := Iff.rfl

theorem invSigma_le : invSigma T μ ≤ mΩ := fun _ hs ↦ hs.1

/-- A measurable observable invariant modulo `μ` is measurable for the invariant σ-algebra. -/
theorem measurable_invSigma {β : Type*} [MeasurableSpace β] {h : Ω → β} (hh : Measurable h)
    (hi : ∀ g, h ∘ T g =ᵐ[μ] h) : Measurable[invSigma T μ] h :=
  fun s hs ↦ ⟨hh hs, fun g ↦ (hi g).preimage s⟩

/-- A single countable π-system suffices to test equality of probability measures on `Ω`. -/
theorem exists_countable_generating_pi [CountablyGenerated Ω] :
    ∃ C : Set (Set Ω), C.Countable ∧ IsPiSystem C ∧ mΩ = generateFrom C := by
  refine ⟨generateSetAlgebra (countableGeneratingSet Ω),
    countable_generateSetAlgebra countable_countableGeneratingSet,
    fun _ hs _ ht _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem hs ht, ?_⟩
  rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]

variable [StandardBorelSpace Ω] [IsFiniteMeasure μ]

/-- Conditional distribution of the point given the invariant σ-algebra. -/
noncomputable abbrev invKernel : @Kernel Ω Ω (invSigma T μ) mΩ :=
  condExpKernel μ (invSigma T μ)

/-- Any `μ`-a.e. property holds under almost every conditional measure; no measurability of
`p` is required. -/
theorem ae_transfer {p : Ω → Prop} (h : ∀ᵐ y ∂μ, p y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂invKernel T μ x, p y := by
  apply ae_of_ae_trim (invSigma_le T μ)
  apply Measure.ae_ae_of_ae_comp
  rwa [condExpKernel_comp_trim (invSigma_le T μ)]

/-- On an invariant set `s`, integrating the conditional probability of `t` gives the mass
of `s ∩ t`. The base integral uses the trimmed measure on the invariant σ-algebra. -/
theorem setLIntegral_invKernel {s t : Set Ω} (hs : MeasurableSet[invSigma T μ] s)
    (ht : MeasurableSet t) :
    (∫⁻ x in s, invKernel T μ x t ∂μ.trim (invSigma_le T μ)) = μ (s ∩ t) := by
  have hdiag : @Measurable Ω (Ω × Ω) mΩ ((invSigma T μ).prod mΩ) Function.diag :=
    (measurable_id'' (invSigma_le T μ)).prodMk measurable_id
  rw [← Measure.compProd_apply_prod (κ := invKernel T μ) hs ht,
    compProd_trim_condExpKernel (invSigma_le T μ)]
  exact Measure.map_apply hdiag (hs.prod ht)

/-- Each measurable test set has the same conditional probability as its preimage. The
exceptional set here may depend on both `g` and `t`. -/
theorem ae_invKernel_preimage (g : G) (hp : MeasurePreserving (T g) μ μ)
    {t : Set Ω} (ht : MeasurableSet t) :
    ∀ᵐ x ∂μ, invKernel T μ x (T g ⁻¹' t) = invKernel T μ x t := by
  apply ae_of_ae_trim (invSigma_le T μ)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    ((invKernel T μ).measurable_coe (hp.measurable ht)) ((invKernel T μ).measurable_coe ht) ?_
  intro s hs _
  rw [setLIntegral_invKernel T μ hs (hp.measurable ht), setLIntegral_invKernel T μ hs ht]
  calc μ (s ∩ T g ⁻¹' t) = μ (T g ⁻¹' (s ∩ t)) :=
        measure_congr ((hs.2 g).symm.inter Filter.EventuallyEq.rfl)
    _ = μ (s ∩ t) := hp.measure_preimage ((invSigma_le T μ _ hs).inter ht).nullMeasurableSet

/-- Almost every conditional measure is preserved by all the transformations simultaneously. -/
theorem ae_preserves [Countable G] (hp : ∀ g, MeasurePreserving (T g) μ μ) :
    ∀ᵐ x ∂μ, ∀ g, MeasurePreserving (T g) (invKernel T μ x) (invKernel T μ x) := by
  obtain ⟨C, hCcount, hCpi, hCgen⟩ := exists_countable_generating_pi (Ω := Ω)
  have hCm {t : Set Ω} (ht : t ∈ C) : MeasurableSet t :=
    hCgen.ge _ (measurableSet_generateFrom ht)
  apply ae_all_iff.2
  intro g
  have htests : ∀ᵐ x ∂μ, ∀ t ∈ C, invKernel T μ x (T g ⁻¹' t) = invKernel T μ x t :=
    (ae_ball_iff hCcount).2 fun t ht ↦ ae_invKernel_preimage T μ g (hp g) (hCm ht)
  filter_upwards [htests] with x hx
  refine ⟨(hp g).measurable, ext_of_generate_finite C hCgen hCpi ?_ ?_⟩
  · exact fun t ht ↦ (Measure.map_apply (hp g).measurable (hCm ht)).trans (hx t ht)
  · rw [Measure.map_apply (hp g).measurable MeasurableSet.univ, preimage_univ]

/-- Given an observable measurable for the conditioning σ-algebra, equality of its two
coordinates holds on the diagonal and therefore under the conditional joint law. -/
theorem ae_pinned_of_measurable_invSigma {β : Type*} [MeasurableSpace β] [MeasurableEq β]
    {h : Ω → β} (hh : Measurable[invSigma T μ] h) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂invKernel T μ x, h y = h x := by
  let : MeasurableSpace (Ω × Ω) := (invSigma T μ).prod mΩ
  have hamb : Measurable h := hh.mono (invSigma_le T μ) le_rfl
  have hrel : MeasurableSet[(invSigma T μ).prod mΩ] {z : Ω × Ω | h z.2 = h z.1} :=
    measurableSet_eq_fun (hamb.comp measurable_snd) (hh.comp measurable_fst)
  have hdiag : @Measurable Ω (Ω × Ω) mΩ ((invSigma T μ).prod mΩ) Function.diag :=
    (measurable_id'' (invSigma_le T μ)).prodMk measurable_id
  apply ae_of_ae_trim (invSigma_le T μ)
  refine Measure.ae_ae_of_ae_compProd (p := fun z : Ω × Ω ↦ h z.2 = h z.1) ?_
  rw [compProd_trim_condExpKernel (invSigma_le T μ)]
  exact (ae_map_iff hdiag.aemeasurable hrel).2 (ae_of_all μ fun _ ↦ rfl)

/-- An invariant measurable real-valued observable has its base-point value almost surely
under almost every conditional measure. -/
theorem ae_pinned {h : Ω → ℝ} (hh : Measurable h) (hi : ∀ g, h ∘ T g =ᵐ[μ] h) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂invKernel T μ x, h y = h x :=
  ae_pinned_of_measurable_invSigma T μ (measurable_invSigma T μ hh hi)

end EC11
