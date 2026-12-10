import Submission.E101.Model.Probe

/-! # Counting tagged pairs in a constant chart

`crossArrayMeasure` is unnormalized: one Dirac per *index pair* in the
base-dependent mask, even when several pairs have the same output. Only the
coefficient is pulled back along the constant chart. In particular the array
of tags is not sampled from a product with the scenery.
-/
namespace E101.Model
open Process Stationary MeasureTheory ProbabilityTheory E101.Bundle Radial Set
open scoped ProbabilityTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {r b : ℕ} {M : StaticMarks μ X A}
  {φ : ∀ i, A i → Coeff b} {F : ProfileFrame Ω r} (C : ConstantChart M φ F)

abbrev localPair (u : Ω × Probed r) := (u.1,u.2.1)

/-- Forget the tags and undo the local chart. -/
def ConstantChart.takePair (u : Ω × Probed r) := (u.1,C.take u.1 u.2.1)

@[fun_prop] theorem ConstantChart.measurable_takePair : Measurable C.takePair :=
  measurable_fst.prodMk (C.mTake.comp (measurable_fst.prodMk measurable_snd.fst))

@[fun_prop] theorem ConstantChart.measurable_put : Measurable (fun t : Ω × Fiber (Coeff b) => C.put t.1 t.2) :=
  (measurable_uncurry_of_continuous_of_measurable (fun z => (C.put z).continuous) C.meas).comp measurable_swap

/-- The single-site equality in `HasConstantMarginal`; no hypothesis on tags. -/
abbrev ConstantMarginalAt (P : Measure (Ω × Probed r)) (k : Measure (Fiber (Coeff b))) : Prop :=
  P.map localPair = (μ.prod k).map (fun t => (t.1,C.put t.1 t.2))

variable {P : Measure (Ω × Probed r)} {k : Measure (Fiber (Coeff b))}

/-- Independence only of the constant-chart coefficient and the microscopic base. -/
theorem ConstantMarginalAt.takePair (h : ConstantMarginalAt C P k) :
    P.map C.takePair = μ.prod k := by
  let take' (t : Ω × Fiber (Coeff r)) := (t.1,C.take t.1 t.2)
  have mt : Measurable take' := measurable_fst.prodMk C.mTake
  change P.map (take' ∘ localPair) = _
  rw [← Measure.map_map mt (measurable_fst.prodMk measurable_snd.fst),h,
    Measure.map_map mt (measurable_fst.prodMk C.measurable_put)]
  refine Eq.trans (b := (μ.prod k).map id) (Measure.map_congr ?_) Measure.map_id
  filter_upwards [Measure.quasiMeasurePreserving_fst (ν := k) |>.ae C.leftInv] with t ht
  exact Prod.ext rfl (ht t.2)

/-- Even if `k` was supplied as an arbitrary measure, the image equality
forces it to have mass one at every site with the given probability base. -/
theorem ConstantMarginalAt.coeff_probability [IsProbabilityMeasure μ] (base : P.fst = μ)
    (h : ConstantMarginalAt C P k) : IsProbabilityMeasure k := by
  have mass : μ.prod k univ = 1 := by
    rw [← h.takePair C,Measure.map_apply C.measurable_takePair MeasurableSet.univ,preimage_univ,
      ← Measure.fst_univ,base,measure_univ]
  -- `prod` is a bind. Nonzero mass rules out its non-a.e.-measurable fallback,
  -- so this computation does not need to assume `SFinite k` in advance.
  have m : AEMeasurable (fun z : Ω => k.map (Prod.mk z)) μ := by
    by_contra hn
    simp [Measure.prod,Measure.bind,Measure.map_of_not_aemeasurable hn] at mass
  rw [Measure.prod,Measure.bind_apply MeasurableSet.univ m] at mass
  exact ⟨by simpa only [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ,
    lintegral_const,measure_univ,mul_one] using mass⟩

/-- The other inverse identity holds on the *observed* local state, not on
all of the ambient local ball. It follows from the image marginal. -/
theorem ConstantMarginalAt.put_take (h : ConstantMarginalAt C P k) :
    ∀ᵐ u ∂P, C.put u.1 (C.take u.1 u.2.1) = u.2.1 := by
  let ok (t : Ω × Fiber (Coeff r)) := C.put t.1 (C.take t.1 t.2) = t.2
  have mok : MeasurableSet {t | ok t} := measurableSet_eq_fun
    (C.measurable_put.comp (measurable_fst.prodMk C.mTake)) measurable_snd
  apply ae_of_ae_map (p := ok) (measurable_fst.prodMk measurable_snd.fst).aemeasurable
  change ∀ᵐ t ∂P.map localPair, ok t
  rw [h,ae_map_iff (measurable_fst.prodMk C.measurable_put).aemeasurable mok]
  exact (Measure.quasiMeasurePreserving_fst.ae C.leftInv).mono fun t ht => congrArg (C.put t.1) (ht t.2)

/-- A joint observation at the two actual flags. No new scalar readout is
computed from `take`; doing so would make an arbitrary choice at blind points. -/
def crossArrayEntry (i j : Role) (p : Cell × Cell) (u : Ω × Probed r) :
    (A i × A j) × PairState (Coeff b) :=
  ((M.mark u.1 p.1 i,M.mark u.1 p.2 j),C.take u.1 u.2.1,u.2.2 ((p.1,i),(p.2,j)))

@[fun_prop] theorem measurable_crossArrayEntry (i j : Role) (p : Cell × Cell) : Measurable (crossArrayEntry C i j p) :=
  (((M.measurable_mark _ _).comp measurable_fst).prodMk ((M.measurable_mark _ _).comp measurable_fst)).prodMk
    ((C.mTake.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk ((measurable_pi_apply _).comp measurable_snd.snd))

/-- Mean of the array entries over a countable mask. The unit-cell sampler
instantiates `hits` with `unitHits (X z) i j`; its measurable counting kernel
realizes this bind, including for unbounded counts. -/
def crossArrayMeasure (i j : Role) (hits : Ω → Set (Cell × Cell)) (P : Measure (Ω × Probed r)) :
    Measure ((A i × A j) × PairState (Coeff b)) :=
  P.bind fun u => Measure.sum fun p : hits u.1 => Measure.dirac (crossArrayEntry C i j p u)

/-- With merely measurable features, the two radial constraints still form a
joint measurable event, including their unrestricted blind fibers. -/
theorem measurableSet_staticPairReads {B : Type*} [MeasurableSpace B] {v w : B → Coeff b}
    (hv : Measurable v) (hw : Measurable w) : MeasurableSet {t : B × PairState (Coeff b) |
      PairReads (linearRead (v t.1)) (linearRead (w t.1)) t.2} := by
  have md (f : B → Coeff b) (hf : Measurable f) : Measurable (fun t : B × PairState (Coeff b) =>
      (linearRead (f t.1)) t.2.1.val) := by
    change Measurable fun t : B × PairState (Coeff b) => dotProduct (f t.1) t.2.1.val
    exact Finset.measurable_sum _ fun i _ => (((measurable_pi_apply i).comp hf).comp measurable_fst).mul
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd.fst))
  have mh : Measurable (fun t : B × PairState (Coeff b) => height t.2.1) :=
    continuous_height.measurable.comp measurable_snd.fst
  exact (measurableSet_eq_fun ((mh.add (md v hv).abs).mul (measurable_subtype_coe.comp measurable_snd.snd.fst))
    (md v hv)).inter (measurableSet_eq_fun ((mh.add (md w hw).abs).mul (measurable_subtype_coe.comp measurable_snd.snd.snd)) (md w hw))

end
end E101.Model
