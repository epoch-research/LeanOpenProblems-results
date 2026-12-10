import Submission.E101.Model.IdentifyBlind
import Submission.E101.Analysis.FitLawMass

/-! # Finite product and boundary-budget tests from the common coupling -/
namespace E101.Model
open MeasureTheory Measure ProbabilityTheory Set Radial Stationary.JetSample
noncomputable section
variable {b : ℕ}

/-- Test one coupling on the finite rectangle and its two coordinate strips.
At a finite coefficient both readings are finite. At infinity they cannot
both be finite, since the two charged sets are disjoint. No particular tag
is prescribed on the blind set. -/
theorem CoupledReadings.finite_tests {z w : Coeff b} {k : Measure (Fiber (Coeff b))}
    {m n : Measure Scalar} [IsProbabilityMeasure k] [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (c : CoupledReadings z w k m n) {D E : Set (Fiber (Coeff b))} (mD : MeasurableSet D)
    (mE : MeasurableSet E) (disj : Disjoint D E)
    (hz : ∀ᵐ x ∂k, x ∉ finitePart ∧ dotProduct z x.val = 0 → x ∈ D)
    (hw : ∀ᵐ x ∂k, x ∉ finitePart ∧ dotProduct w x.val = 0 → x ∈ E) :
    m.real finitePart * n.real finitePart = k.real finitePart ∧
    m.real finitePart - k.real finitePart ≤ k.real D ∧ n.real finitePart - k.real finitePart ≤ k.real E := by
  obtain ⟨ξ,hk,hm,hr⟩ := c.exists_law
  rw [← hk] at hz hw
  have hz' := ae_of_ae_map measurable_fst.aemeasurable hz
  have hw' := ae_of_ae_map measurable_fst.aemeasurable hw
  have tests : ∀ᵐ t ∂ξ,
      (t.2 ∈ finitePart ×ˢ finitePart ↔ t.1 ∈ finitePart) ∧
      (t.2.1 ∈ finitePart → t.1 ∈ finitePart ∪ D) ∧ (t.2.2 ∈ finitePart → t.1 ∈ finitePart ∪ E) := by
    filter_upwards [hr,hz',hw'] with t ⟨r,s⟩ h₁ h₂
    by_cases h : t.1 ∈ finitePart
    · have tag {T : Coeff b →ₗ[ℝ] ℝ} {y : Scalar} (hy : Reads T t.1 y) : y ∈ finitePart :=
        reads_of_mem_finitePart hy h ▸ height_finite_pos _
      exact ⟨iff_of_true ⟨tag r,tag s⟩ h,fun _ => Or.inl h,fun _ => Or.inl h⟩
    · have left (hy : t.2.1 ∈ finitePart) := h₁ ⟨h,(finite_or_annihilates_of_reads r hy).resolve_left h⟩
      have right (hy : t.2.2 ∈ finitePart) := h₂ ⟨h,(finite_or_annihilates_of_reads s hy).resolve_left h⟩
      exact ⟨⟨fun hy => (disjoint_left.mp disj (left hy.1) (right hy.2)).elim,fun hx => (h hx).elim⟩,
        fun hy => Or.inr (left hy),fun hy => Or.inr (right hy)⟩
  have rect (U V : Set Scalar) (mU : MeasurableSet U) (mV : MeasurableSet V) :
      ξ (Prod.snd ⁻¹' (U ×ˢ V)) = m U * n V := by rw [← snd_apply (mU.prod mV),hm,prod_prod]
  have pair : ξ (Prod.snd ⁻¹' (finitePart ×ˢ finitePart)) = ξ (Prod.fst ⁻¹' finitePart) :=
    measure_congr (tests.mono fun _ ht => propext ht.1)
  rw [rect _ _ measurableSet_finitePart measurableSet_finitePart,← fst_apply measurableSet_finitePart,hk] at pair
  have strip (U V : Set Scalar) (mU : MeasurableSet U) (mV : MeasurableSet V)
      (B : Set (Fiber (Coeff b))) (mB : MeasurableSet B)
      (inc : ∀ᵐ t ∂ξ, t.2 ∈ U ×ˢ V → t.1 ∈ finitePart ∪ B) :
      (m U * n V).toReal - k.real finitePart ≤ k.real B := by
    have le : ξ (Prod.snd ⁻¹' (U ×ˢ V)) ≤ ξ (Prod.fst ⁻¹' (finitePart ∪ B)) := measure_mono_ae inc
    rw [rect _ _ mU mV,← fst_apply (measurableSet_finitePart.union mB),hk] at le
    exact sub_le_iff_le_add'.mpr ((ENNReal.toReal_mono (measure_ne_top k _) le).trans (measureReal_union_le _ _))
  refine ⟨by simpa only [measureReal_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal pair,?_,?_⟩
  · simpa only [measure_univ,mul_one,measureReal_def] using strip finitePart univ measurableSet_finitePart
      .univ D mD (tests.mono fun _ ht hy => ht.2.1 hy.1)
  · simpa only [measure_univ,one_mul,measureReal_def] using strip univ finitePart .univ
      measurableSet_finitePart E mE (tests.mono fun _ ht hy => ht.2.2 hy.2)

variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]
  {S : FitLaw.RowLaw R A b} {hs : ∀ i, Measurable (S.speed i)}
  {K : Kernel Plane (Fiber (Coeff b))} {L : ∀ i, Kernel (ℝ × A i) Jet}

/-- Forget the unused partner in an ordered pair test. Only nonzero role
laws are needed, not normalized mark laws or a coupling of all four roles. -/
theorem ae_unary_of_pair_tests {μ : ∀ i, Measure (A i)} [∀ i, SFinite (μ i)] [∀ i, NeZero (μ i)]
    {P : ∀ i, Plane → A i → Prop} (pairs : ∀ i j, i < j → ∀ᵐ q, ∀ᵐ ab ∂(μ i).prod (μ j),
      P i q ab.1 ∧ P j q ab.2) : ∀ i, ∀ᵐ q, ∀ᵐ a ∂μ i, P i q a := by
  intro i; by_cases e : i = 0
  · subst i; filter_upwards [pairs 0 1 (by decide)] with q h
    exact (ae_ae_of_ae_prod h).mono fun _ ha => ha.exists.choose_spec.1
  · filter_upwards [pairs 0 i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm e))] with q h
    exact (FitLaw.freeze_right (P := fun a b => P 0 q a ∧ P i q b) h).mono fun _ ha => ha.exists.choose_spec.2

/-- The plane readout tested in `RowLaw.identify_fit`. -/
def scalarProb {B : Type*} [MeasurableSpace B] {v : B → ℝ} (hv : Measurable v)
    (N : Kernel (ℝ × B) Jet) : Plane × B → ℝ := FitLaw.eventMass (scalarAt hv N) finitePart

@[fun_prop] theorem measurable_scalarProb {B : Type*} [MeasurableSpace B] {v : B → ℝ} (hv : Measurable v)
    (N : Kernel (ℝ × B) Jet) : Measurable (scalarProb hv N) := FitLaw.measurable_eventMass _ measurableSet_finitePart

/-- Finiteness of the jet is read correctly at a.e. time, not necessarily
at a specified time of a boundary jet. -/
theorem scalarProb_line {B : Type*} [MeasurableSpace B] {v : B → ℝ} (hv : Measurable v)
    (N : Kernel (ℝ × B) Jet) [IsMarkovKernel N] (a : B) :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ᵐ q, scalarProb hv N (q,a) = f (Ridge.normal (v a) q) := by
  let f (H : ℝ) := (finiteMass N (H,a)).toReal
  have mf : Measurable f := ((measurable_finiteMass N).comp measurable_prodMk_right).ennreal_toReal
  refine ⟨f,mf,(Ridge.ae_iff_ae_lines (v a) (measurableSet_eq_fun
    ((measurable_scalarProb hv N).comp measurable_prodMk_right) (mf.comp (by unfold Ridge.normal; fun_prop)))).mpr ?_⟩
  apply ae_of_all; intro H
  filter_upwards [ae_scalarAt_finite_on_line hv N H a] with t ht
  simpa only [Function.comp_apply,f,Ridge.normal,add_sub_cancel_right,scalarProb,FitLaw.eventMass,
    measureReal_def] using congrArg ENNReal.toReal ht

variable [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)] [IsMarkovKernel K] [∀ i, IsMarkovKernel (L i)]

/-- Both inputs to the mass test concern the specified kernel. In particular
the four blind charges do not depend on the selected crossing marks. -/
theorem PairCouplings.mass_tests (c : PairCouplings S hs K L) (C : PureCarriers S) :
    (∀ i j, i < j → ∀ᵐ u ∂(volume : Measure Plane).prod ((S.μ i).prod (S.μ j)),
      scalarProb (hs i) (L i) (u.1,u.2.1) * scalarProb (hs j) (L j) (u.1,u.2.2) = FitLaw.eventMass K finitePart u.1) ∧
    ∀ i, ∀ᵐ u ∂(volume : Measure Plane).prod (S.μ i), scalarProb (hs i) (L i) u ∈ Icc 0 1 ∧
      scalarProb (hs i) (L i) u - FitLaw.eventMass K finitePart u.1 ≤ FitLaw.eventMass K (blindSet (C.carrier i)) u.1 := by
  let p i := scalarProb (hs i) (L i)
  let m := FitLaw.eventMass K finitePart
  let d i := FitLaw.eventMass K (blindSet (C.carrier i))
  have allTests (i j : Fin 4) (hij : i < j) : ∀ᵐ q, ∀ᵐ ab ∂(S.μ i).prod (S.μ j),
      (p i (q,ab.1) * p j (q,ab.2) = m q) ∧
      p i (q,ab.1) - m q ≤ d i q ∧ p j (q,ab.2) - m q ≤ d j q := by
    filter_upwards [ae_ae_of_ae_prod (c i j hij)] with q hq
    filter_upwards [hq,quasiMeasurePreserving_fst.ae (C.ae_blindSet i (K q)),
      quasiMeasurePreserving_snd.ae (C.ae_blindSet j (K q))] with ab hc hi hj
    exact hc.finite_tests (measurableSet_blindSet _) (measurableSet_blindSet _) (disjoint_blindSet (C.pairs_span i j hij.ne))
      (hi.mono fun _ hx => hx.mp) (hj.mono fun _ hx => hx.mp)
  have mm := FitLaw.measurable_eventMass K measurableSet_finitePart
  constructor
  · intro i j hij
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun
      (((measurable_scalarProb _ _).comp (measurable_fst.prodMk measurable_snd.fst)).mul
       ((measurable_scalarProb _ _).comp (measurable_fst.prodMk measurable_snd.snd))) (mm.comp measurable_fst))).mpr
    exact (allTests i j hij).mono fun _ h => h.mono fun _ hab => hab.1
  · intro i
    have unary := ae_unary_of_pair_tests (μ := S.μ) (P := fun i q a => p i (q,a) - m q ≤ d i q)
      (fun i j hij => (allTests i j hij).mono fun _ h => h.mono fun _ hab => hab.2) i
    apply (ae_prod_iff_ae_ae _).mpr
    · exact unary.mono fun _ h => h.mono fun _ ha => ⟨⟨measureReal_nonneg,measureReal_le_one⟩,ha⟩
    · exact ((measurable_scalarProb _ _) measurableSet_Icc).inter (measurableSet_le
        ((measurable_scalarProb _ _).sub (mm.comp measurable_fst))
        ((FitLaw.measurable_eventMass _ (measurableSet_blindSet _)).comp measurable_fst))

end
end E101.Model
