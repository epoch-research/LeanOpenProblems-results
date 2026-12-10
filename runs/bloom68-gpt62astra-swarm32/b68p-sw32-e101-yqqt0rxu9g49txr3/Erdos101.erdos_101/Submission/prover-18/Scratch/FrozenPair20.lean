import Submission.Scratch.PairCross20
/-!
# Finite weak laws with a frozen spectator
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.FrozenPair
private theorem rep {Z : Type*} [MeasurableSpace Z] [Nonempty Z] (v : FiniteMeasure Z) :
        (v : Measure Z) = v.mass • (v.normalize : Measure Z) :=
      congrArg FiniteMeasure.toMeasure v.self_eq_mass_smul_normalize
section Families
variable {H E : Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
theorem measurable_family {p : H → FiniteMeasure E} (hp : Continuous p) :
    Measurable (fun h ↦ (p h : Measure E)) := by
  have hclosed (s : Set E) (hs : IsClosed s) : Measurable fun h ↦ (p h : Measure E) s :=
    (upperSemicontinuous_iff_limsup_le.2 fun h ↦
      FiniteMeasure.limsup_measure_closed_le_of_tendsto (hp.tendsto h) hs).measurable
  exact Measurable.measure_of_isPiSystem ((BorelSpace.measurable_eq (α := E)).trans
    borel_eq_generateFrom_isClosed) isPiSystem_isClosed hclosed (hclosed _ isClosed_univ)
def familyKernel (p : C(H, FiniteMeasure E)) : Kernel H E :=
  ⟨fun h ↦ p h, measurable_family p.continuous⟩
@[simp] theorem familyKernel_apply (p : C(H, FiniteMeasure E)) (h : H) :
    familyKernel p h = (p h : Measure E) := rfl
instance [CompactSpace H] (p : C(H, FiniteMeasure E)) : IsFiniteKernel (familyKernel p) := by
  obtain ⟨M,hM⟩ := (isCompact_range (FiniteMeasure.continuous_mass.comp p.continuous)).bddAbove
  exact ⟨⟨M, ENNReal.coe_lt_top, fun h ↦ by
    rw [familyKernel_apply, ← FiniteMeasure.ennreal_mass]; exact_mod_cast hM (mem_range_self h)⟩⟩
def joint [CompactSpace H] (τ : FiniteMeasure H) (p : C(H, FiniteMeasure E)) :
    FiniteMeasure (H × E) := ⟨(τ : Measure H).compProd (familyKernel p), inferInstance⟩
@[simp] theorem joint_toMeasure [CompactSpace H] (τ : FiniteMeasure H) (p : C(H, FiniteMeasure E)) :
    (joint τ p : Measure (H × E)) = (τ : Measure H).compProd (familyKernel p) := rfl
theorem lintegral_joint [CompactSpace H] (τ : FiniteMeasure H) (p : C(H, FiniteMeasure E))
    {g : H × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(joint τ p) = ∫⁻ h, ∫⁻ e, g (h,e) ∂(p h) ∂τ := Measure.lintegral_compProd hg
theorem ae_fiber_of_joint [CompactSpace H] [MeasurableSpace.CountableOrCountablyGenerated H E]
    (τ : FiniteMeasure H) (p : C(H, FiniteMeasure E)) (K : Kernel H E) [IsFiniteKernel K]
    (hK : (τ : Measure H).compProd K = joint τ p) :
    ∀ᵐ h ∂(τ : Measure H), K h = (p h : Measure E) := Kernel.ae_eq_of_compProd_eq (η := familyKernel p) hK
theorem joint_fst [CompactSpace H] (τ : FiniteMeasure H) (p : C(H, FiniteMeasure E)) :
    (joint τ p : Measure (H × E)).fst = (τ : Measure H).withDensity (fun h ↦ (p h).mass) := by
  ext s hs
  rw [Measure.fst_apply hs, ← Set.prod_univ, joint_toMeasure, Measure.compProd_apply_prod hs .univ,
    withDensity_apply _ hs]
  exact lintegral_congr fun _ ↦ FiniteMeasure.ennreal_mass.symm
def normalKernel [Nonempty E] (p : C(H, FiniteMeasure E)) : Kernel H E where
  toFun h := (p h).normalize
  measurable' := by
    classical
    have hm := (FiniteMeasure.continuous_mass.comp p.continuous).measurable
    have hrep (h : H) : ((p h).normalize : Measure E) = if (p h).mass = 0 then
        Measure.dirac (Classical.choice (inferInstance : Nonempty E)) else (p h).mass⁻¹ • (p h : Measure E) := by
      by_cases hz : (p h).mass = 0 <;> simp [FiniteMeasure.normalize, hz]
    simp_rw [hrep]
    apply Measurable.ite (hm (measurableSet_singleton 0)) measurable_const
    apply Measure.measurable_of_measurable_coe; intro s hs
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact hm.inv.coe_nnreal_ennreal.mul ((Measure.measurable_coe hs).comp (measurable_family p.continuous))
@[simp] theorem normalKernel_apply [Nonempty E] (p : C(H, FiniteMeasure E)) (h : H) :
    normalKernel p h = ((p h).normalize : Measure E) := rfl
instance [Nonempty E] (p : C(H, FiniteMeasure E)) : IsMarkovKernel (normalKernel p) :=
  ⟨fun h ↦ (p h).normalize.property⟩
theorem joint_disintegrate [CompactSpace H] (τ : FiniteMeasure H) (p : C(H, FiniteMeasure E))
    (K : Kernel H E) [IsFiniteKernel K] (hK : ∀ h, (p h : Measure E) = (p h).mass • K h) :
    (joint τ p : Measure (H × E)) = (joint τ p : Measure (H × E)).fst.compProd K := by
  ext s hs
  rw [joint_toMeasure, Measure.compProd_apply hs, Measure.compProd_apply hs,
    ← joint_toMeasure, joint_fst, lintegral_withDensity_eq_lintegral_mul (τ : Measure H) (f := fun h ↦ ((p h).mass : ℝ≥0∞))
      (FiniteMeasure.continuous_mass.comp p.continuous).measurable.coe_nnreal_ennreal
      (Kernel.measurable_kernel_prodMk_left (κ := K) hs)]
  apply lintegral_congr; intro h
  rw [familyKernel_apply, hK h]; rfl
end Families
section Weak
variable {H E : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoMetrizableSpace H] [PseudoMetrizableSpace E] [SecondCountableTopology H] [SecondCountableTopology E]
  [Nonempty H] [Nonempty E]
def freeze (p : C(H, FiniteMeasure E)) : C(H, FiniteMeasure (H × E)) where
  toFun h := (diracProba h).toFiniteMeasure.prod (p h)
  continuous_toFun := continuous_iff_continuousAt.2 fun h ↦ PairCross.tendsto_cross_prod
    ((ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_diracProba).tendsto h) (p.continuous.tendsto h)
@[simp] theorem freeze_toMeasure (p : C(H, FiniteMeasure E)) (h : H) :
    (freeze p h : Measure (H × E)) = (p h : Measure E).map (Prod.mk h) := Measure.dirac_prod h
theorem continuous_joint [CompactSpace H] (p : C(H, FiniteMeasure E)) :
    Continuous (fun τ : FiniteMeasure H ↦ joint τ p) := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.2
  intro g
  let F : H →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun h : H ↦ ∫ z, g z ∂(freeze p h : Measure (H × E)), (FiniteMeasure.continuous_integral_boundedContinuousFunction g).comp
      (freeze p).continuous⟩
  convert (FiniteMeasure.continuous_integral_boundedContinuousFunction F) using 1
  ext τ
  rw [joint_toMeasure, Measure.integral_compProd (g.integrable _)]
  apply integral_congr_ae; apply ae_of_all; intro h
  change _ = ∫ z, g z ∂(freeze p h)
  rw [freeze_toMeasure, integral_map measurable_prodMk_left.aemeasurable g.continuous.aestronglyMeasurable]
  rfl
end Weak
section Pair
variable {H A B E : Type*} [TopologicalSpace H]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [PseudoMetrizableSpace A] [SecondCountableTopology A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [PseudoMetrizableSpace B] [SecondCountableTopology B]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty A] [Nonempty B]
def pairs (μ : C(H, FiniteMeasure A)) (ν : C(H, FiniteMeasure B)) (f : C(A × B, E)) :
    C(H, FiniteMeasure E) where
  toFun h := ((μ h).prod (ν h)).map f
  continuous_toFun := continuous_iff_continuousAt.2 fun h ↦
    PairCross.tendsto_pair_map (μ.continuous.tendsto h) (ν.continuous.tendsto h) f f.continuous
@[simp] theorem pairs_toMeasure (μ : C(H, FiniteMeasure A)) (ν : C(H, FiniteMeasure B)) (f : C(A × B, E)) (h : H) :
    (pairs μ ν f h : Measure E) = ((μ h : Measure A).prod (ν h : Measure B)).map f := rfl
@[simp] theorem pairs_mass (μ : C(H, FiniteMeasure A)) (ν : C(H, FiniteMeasure B)) (f : C(A × B, E)) (h : H) :
    (pairs μ ν f h).mass = (μ h).mass * (ν h).mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, pairs_toMeasure, Measure.map_apply f.continuous.measurable .univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.coe_mul,
    FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
variable [MeasurableSpace H] [BorelSpace H] [CompactSpace H] [PseudoMetrizableSpace H]
  [SecondCountableTopology H] [Nonempty H] [PseudoMetrizableSpace E] [SecondCountableTopology E] [Nonempty E]
theorem tendsto_pairs {ι : Type*} {F : Filter ι} {τs : ι → FiniteMeasure H} {τ : FiniteMeasure H}
    (hτ : Tendsto τs F (𝓝 τ)) (μ : C(H, FiniteMeasure A)) (ν : C(H, FiniteMeasure B)) (f : C(A × B,E)) :
    Tendsto (fun i ↦ joint (τs i) (pairs μ ν f)) F (𝓝 (joint τ (pairs μ ν f))) :=
  ((continuous_joint (pairs μ ν f)).tendsto τ).comp hτ
omit [PseudoMetrizableSpace H] [SecondCountableTopology H] [Nonempty H] [SecondCountableTopology E] in
theorem condKernel_pairs [StandardBorelSpace E] (τ : FiniteMeasure H) (μ : C(H, FiniteMeasure A))
    (ν : C(H, FiniteMeasure B)) (f : C(A × B,E)) :
    let σ := (joint τ (pairs μ ν f) : Measure (H × E))
    ∀ᵐ h ∂σ.fst, σ.condKernel h =
      (((μ h).normalize : Measure A).prod ((ν h).normalize : Measure B)).map f := by
  let K := ((normalKernel μ).prod (normalKernel ν)).map f
  have hdis := joint_disintegrate τ (pairs μ ν f) K (fun h ↦ ?_)
  · exact (eq_condKernel_of_measure_eq_compProd K hdis).mono fun h hh ↦ by
      rw [← hh]; simp only [K, Kernel.map_apply _ f.continuous.measurable, Kernel.prod_apply, normalKernel_apply]
  · simp only [pairs_mass, pairs_toMeasure, K, Kernel.map_apply _ f.continuous.measurable,
      Kernel.prod_apply, normalKernel_apply]
    conv_lhs => rw [rep (μ h), rep (ν h)]
    simp only [Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_smul, smul_smul, mul_comm (ν h).mass]
end Pair
section Capped
def Capped (X : Type*) [MeasurableSpace X] (M : ℝ≥0) := {p : FiniteMeasure X // p.mass ≤ M}
namespace Capped
variable {X : Type*} [MeasurableSpace X] {M : ℝ≥0}
instance : Nonempty (Capped X M) := ⟨⟨0, by simp⟩⟩
def mk (p : FiniteMeasure X) (hp : p.mass ≤ M) : Capped X M := ⟨p,hp⟩
def val (p : Capped X M) : FiniteMeasure X := p.1
@[simp] theorem val_mk (p : FiniteMeasure X) (hp : p.mass ≤ M) : (mk p hp).val = p := rfl
variable [TopologicalSpace X] [BorelSpace X]
instance : TopologicalSpace (Capped X M) := inferInstanceAs (TopologicalSpace {p : FiniteMeasure X // p.mass ≤ M})
instance : MeasurableSpace (Capped X M) := borel _
instance : BorelSpace (Capped X M) := ⟨rfl⟩
def unary : C(Capped X M, FiniteMeasure X) := ⟨val, continuous_subtype_val⟩
instance [CompactSpace X] [T2Space X] : CompactSpace (Capped X M) :=
  isCompact_iff_compactSpace.mp (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X M)
instance [MetrizableSpace X] [CompactSpace X] [Nonempty X] : MetrizableSpace (Capped X M) := by
  let d := (diracProba (Classical.choice (inferInstance : Nonempty X))).toFiniteMeasure
  let u : Capped X M → FiniteMeasure X := fun p ↦ p.val + d
  have hc : Continuous u := (unary (X := X) (M := M)).continuous.add continuous_const
  have hn (p : Capped X M) : u p ≠ 0 := by
    intro he
    have hh := congrArg (fun v : FiniteMeasure X ↦ v.mass) he
    change (p.val + d) univ = (0 : FiniteMeasure X).mass at hh
    rw [FiniteMeasure.coeFn_add, Pi.add_apply, show d univ = 1 from ProbabilityMeasure.mass_toFiniteMeasure _,
      FiniteMeasure.zero_mass] at hh
    exact (add_pos_of_nonneg_of_pos (show 0 ≤ p.val univ from bot_le) zero_lt_one).ne' hh
  let g : Capped X M → ℝ≥0 × ProbabilityMeasure X := fun p ↦ ((u p).mass,(u p).normalize)
  have hg : Continuous g := (FiniteMeasure.continuous_mass.comp hc).prodMk
    (continuous_iff_continuousAt.2 fun p ↦ FiniteMeasure.tendsto_normalize_of_tendsto (hc.tendsto p) (hn p))
  apply (hg.isClosedEmbedding ?_).isEmbedding.metrizableSpace
  intro p q e
  have h₁ : (u p).mass = (u q).mass := congrArg Prod.fst e
  have h₂ : (u p).normalize = (u q).normalize := congrArg Prod.snd e
  have eu : u p = u q := by
    calc u p = _ := (u p).self_eq_mass_smul_normalize
         _ = (u q).mass • (u q).normalize.toFiniteMeasure := by rw [h₁,h₂]
         _ = u q := (u q).self_eq_mass_smul_normalize.symm
  apply Subtype.ext
  apply FiniteMeasure.eq_of_forall_apply_eq; intro s _
  change p.val s = q.val s
  have ee : p.val s + d s = q.val s + d s := by
    simpa only [u, FiniteMeasure.coeFn_add, Pi.add_apply] using (congrArg (fun v : FiniteMeasure X ↦ v s) eu)
  exact add_right_cancel ee
theorem measurable_of_toMeasure [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    {Ω : Type*} [MeasurableSpace Ω] {v : Ω → Capped X M}
    (hv : Measurable fun ω ↦ ((v ω).val : Measure X)) : Measurable v := by
  classical
  let G := MeasurableSpace.natGeneratingSequence X
  let U (s : Finset ℕ) := ⋂ i ∈ s, G i
  have hU (s : Finset ℕ) : MeasurableSet (U s) := by
    exact s.finite_toSet.measurableSet_biInter fun i _ ↦ MeasurableSpace.measurableSet_natGeneratingSequence i
  let e (p : Capped X M) (s : Finset ℕ) := (p.val : Measure X) (U s)
  have he : Measurable e := measurable_pi_lambda _ fun s ↦
    (Measure.measurable_coe (hU s)).comp (measurable_family (unary (X := X) (M := M)).continuous)
  have hi : Function.Injective e := by
    intro p q hpq
    apply Subtype.ext; apply FiniteMeasure.toMeasure_injective
    apply ext_of_generate_finite (range U)
    · apply le_antisymm
      · rw [← MeasurableSpace.generateFrom_natGeneratingSequence X]
        apply MeasurableSpace.generateFrom_mono; rintro _ ⟨i,rfl⟩; exact ⟨{i},by simp [U,G]⟩
      · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨s,rfl⟩; exact hU s)
    · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
      exact ⟨s ∪ t, by ext; simp [U, or_imp, forall_and]⟩
    · rintro _ ⟨s,rfl⟩; exact congrFun hpq s
    · change (p.val : Measure X) univ = (q.val : Measure X) univ
      have h := congrFun hpq ∅; simpa only [e,U, Finset.notMem_empty, iInter_false, iInter_univ] using h
  let := TopologicalSpace.metrizableSpaceMetric (Capped X M)
  exact (he.measurableEmbedding hi).measurable_comp_iff.1
    (measurable_pi_lambda _ fun s ↦ (Measure.measurable_coe (hU s)).comp hv)
end Capped
end Capped
theorem exists_spectator_limit {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [CompactSpace H] [MetrizableSpace H] (τs : ℕ → ProbabilityMeasure H) :
    ∃ τ : ProbabilityMeasure H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (τs ∘ φ) atTop (𝓝 τ) := by
  obtain ⟨τ, _, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (τs n))
  exact ⟨τ, φ, hφ, hlim⟩
end Erdos101.FrozenPair
