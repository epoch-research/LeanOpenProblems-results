import Submission.MeanOrbit32

/-!
# Ergodic decomposition of pmp actions of arbitrary countable groups

The code uses finite convex orbit averages in `MeanOrbit32`, not a pointwise ergodic theorem
for an amenable group. Taking the joint vector of invariant limits for a countable generating
π-system as the factor map makes its conditional measures ergodic.
-/

namespace Erdos101.Decomp

open MeasureTheory ProbabilityTheory Set Filter MeanOrbit
open scoped Topology ENNReal

noncomputable section

variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] [MulAction G Ω]

/-- Countably many tests closed under binary intersections. -/
def testSet (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (s : Finset ℕ) : Set Ω := ⋂ j ∈ s, MeasurableSpace.natGeneratingSequence Ω j

lemma measurable_testSet [MeasurableSpace.CountablyGenerated Ω] (s : Finset ℕ) :
    MeasurableSet (testSet Ω s) :=
  MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSpace.measurableSet_natGeneratingSequence k

lemma isPiSystem_testSet [MeasurableSpace.CountablyGenerated Ω] : IsPiSystem (range (testSet Ω)) := by
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
  refine ⟨s ∪ t, ?_⟩
  ext i
  simp only [testSet, mem_inter_iff, mem_iInter, Finset.mem_union]
  constructor
  · exact fun h => ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩
  · exact fun ⟨h1,h2⟩ j hj => hj.elim (h1 j) (h2 j)

lemma generateFrom_testSet [MeasurableSpace.CountablyGenerated Ω] :
    MeasurableSpace.generateFrom (range (testSet Ω)) = ‹MeasurableSpace Ω› := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨s, rfl⟩; exact measurable_testSet s
  · apply (MeasurableSpace.generateFrom_natGeneratingSequence Ω).ge.trans
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨{j}, by simp [testSet]⟩

/-- An invariant finite measure integrates each convex orbit average of an indicator to its
original mass. This works for restricted invariant measures as well as for probabilities. -/
theorem integral_avg {ν : Measure Ω} [IsFiniteMeasure ν]
    (hT : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) ν ν)
    {A : Set Ω} (hA : MeasurableSet A) (a : Weights G) :
    ∫ x, a.indicatorAvg A x ∂ν = ν.real A := by
  let : MeasurableConstSMul G Ω := ⟨fun g => (hT g).measurable⟩
  let φ := A.indicator fun _ : Ω => (1 : ℝ)
  have hφ : Integrable φ ν := (integrable_const 1).indicator hA
  have hg : ∀ g : G, Integrable (fun x : Ω => φ (g • x)) ν := fun g =>
    ((hT g).integrable_comp hφ.aestronglyMeasurable).mpr hφ
  unfold Weights.indicatorAvg Weights.avg
  change ∫ x, ∑g ∈ a.s, a.w g * φ (g • x) ∂ν = ν.real A
  rw [integral_finsetSum _ (fun g _ => (hg g).const_mul (a.w g))]
  simp only [integral_const_mul, (hT _).integral_comp (measurableEmbedding_const_smul _) φ]
  rw [← Finset.sum_mul, a.sum_one, one_mul]
  exact integral_indicator_one hA

/-- Constant successful orbit-average limits identify the generator probabilities. -/
theorem real_eq_of_avg_limit {ν : Measure Ω} [IsFiniteMeasure ν]
    (hT : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) ν ν) {A : Set Ω} (hA : MeasurableSet A)
    (a : ℕ → Weights G) {z : ℝ}
    (h : ∀ᵐ x ∂ν, Tendsto (fun n => (a n).indicatorAvg A x) atTop (𝓝 z)) :
    ν.real A = ν.real univ * z := by
  have hd := tendsto_integral_of_dominated_convergence (μ := ν) (f := fun _ => z)
    (fun _ => (1 : ℝ)) (fun k => ((a k).measurable_indicatorAvg (fun g => (hT g).measurable) hA).aestronglyMeasurable)
    (integrable_const 1) (fun k => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg ((a k).indicatorAvg_mem_Icc A x).1]; exact ((a k).indicatorAvg_mem_Icc A x).2)
    h
  simpa [integral_avg hT hA, integral_const, smul_eq_mul] using hd

/-- After conditioning on a joint constant vector of orbit-average limits, the conditional
probability is ergodic. The restriction to each a.e.-invariant test set is dealt with
*after* the common conull event for the countably many generators. -/
theorem ergodic_of_avg_limit [MeasurableSpace.CountablyGenerated Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (hT : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) ν ν)
    (a : Finset ℕ → ℕ → Weights G) (z : Finset ℕ → ℝ)
    (h : ∀ᵐ x ∂ν, ∀ j, Tendsto (fun n => (a j n).indicatorAvg (testSet Ω j) x) atTop (𝓝 (z j))) :
    ErgodicSMul G Ω ν := by
  have : SMulInvariantMeasure G Ω ν := ⟨fun g _ hA => (hT g).measure_preimage hA.nullMeasurableSet⟩
  constructor
  intro s hs hi
  have hTs (g : G) : MeasurePreserving (g • · : Ω → Ω) (ν.restrict s) (ν.restrict s) := by
    simpa only [Measure.restrict_congr_set (hi g)] using (hT g).restrict_preimage hs
  have hprop : ν.restrict s = ν s • ν := by
    apply ext_of_generate_finite (range (testSet Ω)) generateFrom_testSet.symm isPiSystem_testSet
    · rintro _ ⟨j,rfl⟩
      have h1 := real_eq_of_avg_limit hTs (measurable_testSet j) (a j) (ae_restrict_of_ae (h.mono fun x hx => hx j))
      have h2 := real_eq_of_avg_limit hT (measurable_testSet j) (a j) (h.mono fun x hx => hx j)
      have hν : ν.real (testSet Ω j) = z j := by simpa using h2
      rw [← hν] at h1
      simpa [measureReal_def, Measure.smul_apply, smul_eq_mul] using congrArg ENNReal.ofReal h1
    · simp
  rw [eventuallyConst_set, ae_iff, ae_iff]
  have heq := congrArg (fun σ : Measure Ω => σ sᶜ) hprop
  simp [Measure.restrict_apply hs.compl, Measure.smul_apply, smul_eq_mul, eq_comm] at heq
  rcases heq with h0 | h0
  · right; simpa using h0.symm
  · left; exact h0.symm

section Conditional

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Conditional laws over an everywhere invariant observable are themselves preserved;
for each fixed group element there is only a null set of exceptional conditioning values. -/
theorem preserving_cond_ae {g : G} (hg : MeasurePreserving (g • · : Ω → Ω) μ μ)
    {X : Ω → Y} (hm : Measurable X) (hinv : X ∘ (g • · : Ω → Ω) =ᵐ[μ] X) :
    ∀ᵐ z ∂ μ.map X, MeasurePreserving (g • · : Ω → Ω) (condDistrib id X μ z) (condDistrib id X μ z) := by
  have hh := condDistrib_map (ν := μ) (X := X) (Y := id) (f := (g • · : Ω → Ω))
    hm.aemeasurable aemeasurable_id hg.measurable.aemeasurable
  have hmap := Measure.map_congr (mβ := ‹MeasurableSpace Y›) hinv
  have hcond := condDistrib_congr (mβ := ‹MeasurableSpace Y›)
    (Filter.EventuallyEq.rfl : (g • · : Ω → Ω) =ᵐ[μ] (g • ·)) hinv
  simp only [hg.map_eq, hmap, Function.id_comp, hcond] at hh
  have hc := condDistrib_comp (μ := μ) (mβ := ‹MeasurableSpace Y›) X aemeasurable_id hg.measurable
  rw [Function.comp_id] at hc
  filter_upwards [hh, hc] with z h1 h2
  exact ⟨hg.measurable, (Kernel.map_apply _ hg.measurable _).symm.trans (h2.symm.trans h1.symm)⟩

/-- Conditional laws are supported on the named fibers. -/
theorem ae_on_fiber [MeasurableEq Y] {X : Ω → Y} (hm : Measurable X) :
    ∀ᵐ z ∂ μ.map X, ∀ᵐ x ∂condDistrib id X μ z, X x = z := by
  apply Measure.ae_ae_of_ae_compProd (p := fun p : Y × Ω => X p.2 = p.1)
  rw [compProd_map_condDistrib aemeasurable_id]
  exact (ae_map_iff (hm.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hm.comp measurable_snd) measurable_fst)).mpr <| ae_of_all _ fun _ => rfl

end Conditional

/-- Coordinate space for the countable family of component masses. -/
abbrev Parameter := Finset ℕ → ℝ

/-- Ergodic decomposition on a standard Borel space, with a measurable invariant parameter,
exact mixture law, conditional ergodicity, and the support and action on its fibers. -/
theorem ergodic_decomposition [Countable G] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hT : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) μ μ) :
    ∃ X : Ω → Parameter, Measurable X ∧ (∀ (g : G) x, X (g • x) = X x) ∧
      ⇑(condDistrib id X μ) ∘ₘ μ.map X = μ ∧
      ∀ᵐ z ∂ μ.map X, ErgodicSMul G Ω (condDistrib id X μ z) ∧
        (∀ g : G, MeasurePreserving (g • · : Ω → Ω) (condDistrib id X μ z) (condDistrib id X μ z)) ∧
        ∀ᵐ x ∂condDistrib id X μ z, X x = z := by
  obtain ⟨a, f, _, hm, hi, _, hlim⟩ := exists_indicator_averages_family hT (testSet Ω) measurable_testSet
  let X : Ω → Parameter := fun x j => f j x
  have hXm : Measurable X := measurable_pi_lambda _ hm
  have hXi (g : G) (x : Ω) : X (g • x) = X x := funext fun j => hi j g x
  have hmix : ⇑(condDistrib id X μ) ∘ₘ μ.map X = μ := by rw [condDistrib_comp_map hXm.aemeasurable aemeasurable_id, Measure.map_id]
  have hl := Measure.ae_ae_of_ae_comp (hmix.symm ▸ hlim)
  have hp := ae_all_iff.mpr fun g : G => preserving_cond_ae (hT g) hXm (ae_of_all _ (hXi g))
  refine ⟨X, hXm, hXi, hmix, ?_⟩
  filter_upwards [hp, ae_on_fiber (μ := μ) hXm, hl] with z hz hf hl
  refine ⟨ergodic_of_avg_limit hz a z ?_, hz, hf⟩
  filter_upwards [hf,hl] with x hx hxl
  exact fun j => by simpa only [← hx] using hxl j

section FullAction

variable [MeasurableSpace G] [MeasurableSMul₂ G Ω]

/-- For a measurably parametrized probability, the stabilizer-membership relation in
(group,parameter) is measurable. The countable π-generator suffices, avoiding any topology
on the group of measure-preserving bijections. -/
theorem measurableSet_preserving {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Ω]
    (K : Kernel Y Ω) [IsMarkovKernel K] :
    MeasurableSet {p : G × Y | MeasurePreserving (p.1 • · : Ω → Ω) (K p.2) (K p.2)} := by
  let A := testSet Ω
  suffices heq : {p : G × Y | MeasurePreserving (p.1 • · : Ω → Ω) (K p.2) (K p.2)} =
      ⋂ j : Finset ℕ, {p : G × Y | K p.2 ((p.1 • ·) ⁻¹' A j) = K p.2 (A j)} by
    rw [heq]
    apply MeasurableSet.iInter
    intro j
    let κ : Kernel (G × Y) Ω := K.comap Prod.snd measurable_snd
    have hL : Measurable fun v : G × Y => K v.2 ((v.1 • ·) ⁻¹' A j) := by
      refine Kernel.measurable_kernel_prodMk_left (κ := κ)
        (t := {q : (G × Y) × Ω | q.1.1 • q.2 ∈ A j}) ?_
      exact (measurable_fst.fst.smul measurable_snd) (measurable_testSet j)
    exact measurableSet_eq_fun hL ((K.measurable_coe (measurable_testSet j)).comp measurable_snd)
  ext p
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · intro h j
    exact h.measure_preimage (measurable_testSet j).nullMeasurableSet
  · intro h
    refine ⟨measurable_const_smul _, ext_of_generate_finite (range A) generateFrom_testSet.symm
      isPiSystem_testSet ?_ ?_⟩
    · rintro _ ⟨j,rfl⟩
      rw [Measure.map_apply (measurable_const_smul _) (measurable_testSet j), h]
    · rw [Measure.map_apply (measurable_const_smul _) MeasurableSet.univ]; simp

/-- A conull subgroup is the whole group. The left translates of null sets are assumed null
(`haar` need not be normalized or finite). -/
theorem all_preserving_of_ae (haar : Measure G) [NeZero haar]
    (ha : ∀ g : G, Measure.QuasiMeasurePreserving (g * ·) haar haar) (ν : Measure Ω)
    (h : ∀ᵐ g ∂haar, MeasurePreserving (g • · : Ω → Ω) ν ν) :
    ∀ g : G, MeasurePreserving (g • · : Ω → Ω) ν ν := by
  intro g
  obtain ⟨u, hu, hgu⟩ := (h.and ((ha g).tendsto_ae h)).exists
  have hinv := hu.symm (MeasurableEquiv.smul u)
  have hcomp := hgu.comp hinv
  simpa [Function.comp_def, mul_smul] using hcomp

/-- Simultaneous action on almost all conditional probabilities. This includes uncountable
jointly measurable actions; it's not enough to intersect uncountably many conull sets. -/
theorem all_cond_preserving {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Ω]
    {ρ : Measure Y} [SFinite ρ] (K : Kernel Y Ω) [IsMarkovKernel K]
    (haar : Measure G) [NeZero haar] [SFinite haar]
    (ha : ∀ g : G, Measure.QuasiMeasurePreserving (g * ·) haar haar)
    (h : ∀ g : G, ∀ᵐ z ∂ρ, MeasurePreserving (g • · : Ω → Ω) (K z) (K z)) :
    ∀ᵐ z ∂ρ, ∀ g : G, MeasurePreserving (g • · : Ω → Ω) (K z) (K z) := by
  have hh := (Measure.ae_ae_comm (μ := haar) (ν := ρ) (p := fun (g : G) (z : Y) =>
        MeasurePreserving (g • · : Ω → Ω) (K z) (K z)) (measurableSet_preserving K)).mp (ae_of_all _ h)
  exact hh.mono fun z hz => all_preserving_of_ae haar ha (K z) hz

/-- Ergodic decomposition for a jointly measurable action with a nonzero left-quasi-invariant
s-finite measure on its parameter group. In particular applies to full Euclidean translations,
also on Borel skew products. Outputs one common conull set for ALL group transformations. -/
theorem ergodic_decomposition_full [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hT : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) μ μ)
    (haar : Measure G) [NeZero haar] [SFinite haar]
    (ha : ∀ g : G, Measure.QuasiMeasurePreserving (g * ·) haar haar) :
    ∃ X : Ω → Parameter, Measurable X ∧ (∀ g : G, X ∘ (g • ·) =ᵐ[μ] X) ∧
      ⇑(condDistrib id X μ) ∘ₘ μ.map X = μ ∧
      ∀ᵐ z ∂ μ.map X, ErgodicSMul G Ω (condDistrib id X μ z) ∧
        (∀ g : G, MeasurePreserving (g • · : Ω → Ω) (condDistrib id X μ z) (condDistrib id X μ z)) ∧
        ∀ᵐ x ∂condDistrib id X μ z, X x = z := by
  let A := testSet Ω
  choose a f hm hi hl using fun j => exists_orbit_averages_ae hT
    (memLp_indicator_const 2 (measurable_testSet j) (1 : ℝ) (Or.inr (measure_ne_top μ (A j))))
  let X : Ω → Parameter := fun x j => f j x
  have hXm : Measurable X := measurable_pi_lambda _ hm
  have hXi (g : G) : X ∘ (g • · : Ω → Ω) =ᵐ[μ] X :=
    (ae_all_iff.mpr fun j => hi j g).mono fun _ hx => funext hx
  have hmix : ⇑(condDistrib id X μ) ∘ₘ μ.map X = μ := by
    rw [condDistrib_comp_map hXm.aemeasurable aemeasurable_id, Measure.map_id]
  have hlim := Measure.ae_ae_of_ae_comp (hmix.symm ▸ ae_all_iff.mpr hl)
  have hp := all_cond_preserving (ρ := μ.map X) (condDistrib id X μ) haar ha
    (fun g => preserving_cond_ae (hT g) hXm (hXi g))
  refine ⟨X, hXm, hXi, hmix, ?_⟩
  filter_upwards [hp, ae_on_fiber (μ := μ) hXm, hlim] with z hz hf hlim
  refine ⟨ergodic_of_avg_limit hz a z ?_, hz, hf⟩
  filter_upwards [hf,hlim] with x hx hxl
  exact fun j => by simpa only [← hx, X, Weights.indicatorAvg] using hxl j

end FullAction

section Euclidean

/-- Ergodic components for the full two-dimensional Euclidean translation action.
No continuity in the configuration or in the marks is assumed, only joint measurability. -/
theorem ergodic_decomposition_plane [StandardBorelSpace Ω] [Nonempty Ω] [AddAction (ℝ × ℝ) Ω]
    [MeasurableVAdd₂ (ℝ × ℝ) Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : ∀ t : ℝ × ℝ, MeasurePreserving (t +ᵥ · : Ω → Ω) μ μ) :
    ∃ X : Ω → Parameter, Measurable X ∧ (∀ t : ℝ × ℝ, X ∘ (t +ᵥ ·) =ᵐ[μ] X) ∧
      ⇑(condDistrib id X μ) ∘ₘ μ.map X = μ ∧
      ∀ᵐ z ∂ μ.map X, ErgodicVAdd (ℝ × ℝ) Ω (condDistrib id X μ z) ∧
        (∀ t : ℝ × ℝ, MeasurePreserving (t +ᵥ · : Ω → Ω) (condDistrib id X μ z) (condDistrib id X μ z)) ∧
        ∀ᵐ x ∂condDistrib id X μ z, X x = z := by
  let H := Multiplicative (ℝ × ℝ)
  let : MeasurableSpace H := (inferInstance : MeasurableSpace (ℝ × ℝ))
  let : MeasurableSMul₂ H Ω := ⟨(measurable_vadd (M := ℝ × ℝ) (α := Ω))⟩
  let vol : Measure H := (volume : Measure (ℝ × ℝ))
  let : NeZero vol := (inferInstance : NeZero (volume : Measure (ℝ × ℝ)))
  let : SFinite vol := (inferInstance : SFinite (volume : Measure (ℝ × ℝ)))
  have hv : ∀ h : H, Measure.QuasiMeasurePreserving (h * ·) vol vol := fun h =>
    (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) h.toAdd).quasiMeasurePreserving
  obtain ⟨X,hm,hi,hmix,he⟩ := ergodic_decomposition_full (G := H) (μ := μ) hT vol hv
  refine ⟨X,hm,hi,hmix,?_⟩
  filter_upwards [he] with z hz
  have : VAddInvariantMeasure (ℝ × ℝ) Ω (condDistrib id X μ z) :=
    ⟨fun t _ hu => (hz.2.1 (.ofAdd t)).measure_preimage hu.nullMeasurableSet⟩
  exact ⟨⟨hz.1.aeconst_of_forall_preimage_smul_ae_eq⟩, hz.2⟩

end Euclidean

section Selection

/-- An invariant random variable with a countably separated codomain in an ergodic system
is almost surely constant. This is the group-action version of the usual map theorem. -/
theorem ae_const {μ : Measure Ω} [ErgodicSMul G Ω μ] {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated Y] [Nonempty Y] {X : Ω → Y} (hX : Measurable X)
    (hinv : ∀ g : G, X ∘ (g • · : Ω → Ω) =ᵐ[μ] X) : ∃ c, X =ᵐ[μ] Function.const Ω c := by
  apply Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro U hU
  apply (eventuallyConst_set (s := X ⁻¹' U)).mp
  apply ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) (hX hU)
  intro g
  filter_upwards [hinv g] with x hx
  change (X (g • x) ∈ U) = (X x ∈ U)
  exact congrArg (· ∈ U) hx

/-- For any invariant probability-mixture representation of an ergodic law, the component
laws agree with that law almost everywhere (absolute continuity of individual components
is *not* assumed). -/
theorem ae_eq_of_ergodic_mixture [MeasurableSpace.CountablyGenerated Ω] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [ErgodicSMul G Ω μ]
    (hT : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) μ μ)
    (K : Kernel Y Ω) [IsMarkovKernel K] {ρ : Measure Y} (hmix : ⇑K ∘ₘ ρ = μ)
    (hinv : ∀ᵐ z ∂ρ, ∀ g : G, MeasurePreserving (g • · : Ω → Ω) (K z) (K z)) :
    ∀ᵐ z ∂ρ, K z = μ := by
  let A := testSet Ω
  have hconst (j : Finset ℕ) : ∃ (a : ℕ → Weights G), ∀ᵐ x ∂μ,
      Tendsto (fun n => (a n).indicatorAvg (A j) x) atTop (𝓝 (μ.real (A j))) := by
    obtain ⟨a,f,hm,hi,hl⟩ := exists_orbit_averages_ae hT
      (memLp_indicator_const 2 (measurable_testSet j) (1 : ℝ) (Or.inr (measure_ne_top μ (A j))))
    obtain ⟨z,hz⟩ := ae_const (G := G) hm hi
    have hh : ∀ᵐ x ∂μ, Tendsto (fun n => (a n).indicatorAvg (A j) x) atTop (𝓝 z) := by
      filter_upwards [hl,hz] with x hx heq
      exact (congrArg (fun y => Tendsto (fun n => (a n).indicatorAvg (A j) x) atTop (𝓝 y)) heq).mp hx
    have heq : μ.real (A j) = z := by simpa [A] using real_eq_of_avg_limit hT (measurable_testSet j) a hh
    exact ⟨a, heq.symm ▸ hh⟩
  choose a hj using hconst
  have hA : ∀ᵐ x ∂⇑K ∘ₘ ρ, ∀ j, Tendsto (fun n => (a j n).indicatorAvg (A j) x) atTop (𝓝 (μ.real (A j))) := by
    rw [hmix]; exact ae_all_iff.mpr hj
  have hall := Measure.ae_ae_of_ae_comp hA
  filter_upwards [hinv,hall] with z hz hl
  apply ext_of_generate_finite _ generateFrom_testSet.symm isPiSystem_testSet _ (by simp)
  rintro _ ⟨j,rfl⟩
  have heq := real_eq_of_avg_limit hz (measurable_testSet j) (a j) (hl.mono fun x hx => hx j)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (K z) _) (measure_ne_top μ _)).mp (by simpa [A, measureReal_def] using heq)

/-- When the underlying factor of the original law is already ergodic, taking ergodic
components in a marked extension preserves exactly that factor law (even if the components
are singular with respect to the extension). -/
theorem component_factor_marginal {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    [MeasurableSpace.CountablyGenerated W] [MulAction G W] {ρ : Measure Y} {μ : Measure Ω}
    (K : Kernel Y Ω) [IsMarkovKernel K] (hmix : ⇑K ∘ₘ ρ = μ)
    (hinv : ∀ᵐ z ∂ρ, ∀ g : G, MeasurePreserving (g • · : Ω → Ω) (K z) (K z))
    {ν : Measure W} [IsProbabilityMeasure ν] [ErgodicSMul G W ν] (π : Ω → W)
    (hπ : MeasurePreserving π μ ν) (he : ∀ (g : G) x, π (g • x) = g • π x)
    (hT : ∀ g : G, MeasurePreserving (g • · : W → W) ν ν) : ∀ᵐ z ∂ρ, (K z).map π = ν := by
  have : IsMarkovKernel (K.map π) := Kernel.IsMarkovKernel.map K hπ.measurable
  have hp : ⇑(K.map π) ∘ₘ ρ = ν := by rw [← Measure.map_comp _ _ hπ.measurable, hmix, hπ.map_eq]
  have hg : ∀ᵐ z ∂ρ, ∀ g : G, MeasurePreserving (g • · : W → W) (K.map π z) (K.map π z) := by
    filter_upwards [hinv] with z hz g
    rw [Kernel.map_apply K hπ.measurable]
    have hfun : (g • · : W → W) ∘ π = π ∘ (g • · : Ω → Ω) := funext fun x => (he g x).symm
    refine ⟨(hT g).measurable, ?_⟩
    rw [Measure.map_map (hT g).measurable hπ.measurable, hfun,
      ← Measure.map_map hπ.measurable (hz g).measurable, (hz g).map_eq]
  simpa only [Kernel.map_apply K hπ.measurable] using ae_eq_of_ergodic_mixture hT (K.map π) hp hg

/-- Positive-mass selection retaining arbitrary a.e. component tests, including finite
integrability of marked intensities. -/
theorem exists_positive_component {Y : Type*} [MeasurableSpace Y] (K : Kernel Y Ω)
    {ρ : Measure Y} {μ : Measure Ω} (hmix : ⇑K ∘ₘ ρ = μ) {S : Set Ω} (hs : MeasurableSet S)
    (hp : μ S ≠ 0) {P : Y → Prop} (hP : ∀ᵐ z ∂ρ, P z) : ∃ z, P z ∧ K z S ≠ 0 := by
  by_contra! hn
  apply hp
  rw [← hmix, Measure.bind_apply hs K.aemeasurable]
  exact (lintegral_congr_ae (hP.mono fun x hx => hn x hx)).trans (by simp)

end Selection

end

end Erdos101.Decomp
