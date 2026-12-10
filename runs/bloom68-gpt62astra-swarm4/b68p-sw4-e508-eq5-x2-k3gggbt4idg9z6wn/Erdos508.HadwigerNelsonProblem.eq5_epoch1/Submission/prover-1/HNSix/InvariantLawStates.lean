import Submission.HNSix.InvariantLawFixed

/-! Averaging probability laws on a compact Hausdorff space. We use the image
of probability measures in the product of their real continuous-test integrals.
This image is compact by Prokhorov and is Hausdorff, even when the weak topology
on *all* Borel probabilities need not be Hausdorff. We take the regular
representative only after performing both fixed-point arguments. -/

noncomputable section
namespace HNSix.InvariantLaw
open Set MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported ENNReal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private abbrev Test (X : Type*) [TopologicalSpace X] := X →ᵇ ℝ
private abbrev Values (X : Type*) [TopologicalSpace X] := Test X → ℝ

private def moment (μ : ProbabilityMeasure X) : Values X := fun f => ∫ x, f x ∂(μ : Measure X)

private theorem compact_moments : IsCompact (range (moment (X := X))) :=
  isCompact_range (continuous_pi fun f => ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)

omit [T2Space X] [CompactSpace X] in
private theorem convex_moments : Convex ℝ (range (moment (X := X))) := by
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb hab
  let γ : Measure X := ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)
  have hγ : IsProbabilityMeasure γ := by
    constructor
    simp [γ, ← ENNReal.ofReal_add ha hb, hab]
  refine ⟨⟨γ,hγ⟩, ?_⟩
  funext f
  change ∫ x, f x ∂γ = a • (∫ x, f x ∂(μ : Measure X)) + b • (∫ x, f x ∂(ν : Measure X))
  rw [show γ = _ from rfl, integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
    ((f.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- Push a vector of test values along a homeomorphism by reindexing coordinates. -/
private def push (h : X ≃ₜ X) : Values X →L[ℝ] Values X where
  toFun L f := L (f.compContinuous (⟨h,h.continuous⟩ : C(X, X)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun f => continuous_apply (f.compContinuous (⟨h,h.continuous⟩ : C(X, X)))

omit [T2Space X] [CompactSpace X] in
private theorem push_moments (h : X ≃ₜ X) : MapsTo (push h) (range moment) (range moment) := by
  rintro _ ⟨μ,rfl⟩
  refine ⟨μ.map h.continuous.measurable.aemeasurable, ?_⟩
  funext f
  exact integral_map h.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem push_relation (a b c d : X ≃ₜ X) (h : ∀ x, a (b x) = c (d x)) (L : Values X) :
    push a (push b L) = push c (push d L) := by
  funext f
  apply congrArg L
  exact BoundedContinuousFunction.ext (fun x => congrArg f (h x))

/-- A normalized test vector has a regular probability representative. Its
stabilizer fixes that representative on every Borel set, not just on cylinders. -/
private theorem regular_representative (L : Values X) (hL : L ∈ range moment) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ h : X ≃ₜ X, push h L = L → MeasurePreserving h μ μ := by
  obtain ⟨p, rfl⟩ := hL
  obtain ⟨μ, hreg, hfin, hsame⟩ := (p : Measure X).exists_regular_eq_of_compactSpace
  have hprob : IsProbabilityMeasure μ := by
    constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    simpa [measureReal_def] using (hsame (1 : Test X)).symm
  refine ⟨μ, hprob, hreg, fun h hh => ⟨h.continuous.measurable, ?_⟩⟩
  have : (μ.map h).Regular := Measure.Regular.map h
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g := f.toBoundedContinuousFunction
  calc
    ∫ x, f x ∂μ.map h = ∫ x, f (h x) ∂μ :=
      integral_map h.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
    _ = moment p (g.compContinuous (⟨h,h.continuous⟩ : C(X, X))) :=
      (hsame (g.compContinuous (⟨h,h.continuous⟩ : C(X, X)))).symm
    _ = moment p g := congrFun hh g
    _ = ∫ x, f x ∂μ := hsame g

/-- Two-stage invariant averaging. It suffices for the second family to normalize
the first. There is no continuity or measurability assumption in either index. -/
theorem exists_two_stage_law (x₀ : X) {I J : Type*} (T : I → X ≃ₜ X) (R : J → X ≃ₜ X)
    (hT : ∀ i k, Function.Commute (T i) (T k)) (hR : ∀ j k, Function.Commute (R j) (R k))
    (hn : ∀ i j, ∃ i', ∀ x, T i (R j x) = R j (T i' x)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ i, MeasurePreserving (T i) μ μ) ∧ ∀ j, MeasurePreserving (R j) μ μ := by
  let K := range (moment (X := X))
  let A (i : I) := {L : Values X | push (T i) L = L}
  let D := K ∩ ⋂ i, A i
  have hc : IsCompact K := compact_moments
  have hv : Convex ℝ K := convex_moments
  have hne : K.Nonempty := ⟨_, ⟨(⟨Measure.dirac x₀, inferInstance⟩ : ProbabilityMeasure X), rfl⟩⟩
  obtain ⟨L,hL,hfix⟩ := common_fixed hc hv hne (fun i => push (T i)) (fun i => push_moments _)
    (fun i k => push_relation _ _ _ _ (hT i k))
  have hDne : D.Nonempty := ⟨L,hL,mem_iInter.mpr (fun i => (hfix i : L ∈ A i))⟩
  have hDc : IsCompact D := hc.inter_right (isClosed_iInter fun i =>
    isClosed_eq (push (T i)).continuous continuous_id)
  have hDv : Convex ℝ D := by
    apply hv.inter (convex_iInter ?_)
    intro i x hx y hy a b _ _ _
    change push (T i) (a • x + b • y) = _
    simp only [map_add, map_smul, show push (T i) x = x from hx, show push (T i) y = y from hy]
  have hDn (j : J) : MapsTo (push (R j)) D D := by
    intro x hx
    refine ⟨push_moments _ hx.1, mem_iInter.mpr fun i => ?_⟩
    obtain ⟨i', hi'⟩ := hn i j
    change push (T i) (push (R j) x) = push (R j) x
    rw [push_relation _ _ _ _ hi', show push (T i') x = x from mem_iInter.mp hx.2 i']
  obtain ⟨M,hM,hRM⟩ := common_fixed hDc hDv hDne (fun j => push (R j)) hDn
    (fun j k => push_relation _ _ _ _ (hR j k))
  obtain ⟨μ,hp,hr,hμ⟩ := regular_representative M hM.1
  exact ⟨μ,hp,hr,fun i => hμ _ (mem_iInter.mp hM.2 i),fun j => hμ _ (hRM j)⟩

end HNSix.InvariantLaw
