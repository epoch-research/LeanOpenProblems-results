import Submission.E101.Model.SceneSampleBasic

/-! # The counting kernel in the physical receiving cell

One atom per ordered pair of representative *indices*. `unitTaggedKernel`
allows a client also to retain the radial state or an index. Its counting
mask is base-only; the two tags themselves are actual fiber coordinates.
-/
namespace E101.Model
open Process Stationary MeasureTheory ProbabilityTheory Set Filter Radial
open scoped ENNReal Classical ProbabilityTheory Topology BoundedContinuousFunction
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code}
  {gap : ℝ} {r : ℕ} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

abbrev PairOutput (A B : Type*) := (A × B) × (JetSample.Scalar × JetSample.Scalar)

def unitHits (x : Code) (i j : Role) : Set (Cell × Cell) := {p | isRep x (p.1,i) ∧ isRep x (p.2,j) ∧
  flagPoint x (p.1,i) (p.2,j) ∈ crossSquare 1}

theorem measurableSet_unitHit (D : IsDrawing μ gap X) (i j : Role) (p : Cell × Cell) :
    MeasurableSet {z | p ∈ unitHits (X z) i j} :=
  ((measurableSet_isRep _).preimage D.measurable).inter (((measurableSet_isRep _).preimage D.measurable).inter
    ((measurableSet_crossSquare _).preimage ((measurable_flagPoint ..).comp D.measurable)))

def pairOutput (M : StaticMarks μ X A) (i j : Role) (p : Cell × Cell) (u : Ω × Probed r) : PairOutput (A i) (A j) :=
  ((M.mark u.1 p.1 i,M.mark u.1 p.2 j),u.2.2 ((p.1,i),(p.2,j)))

@[fun_prop] theorem measurable_pairOutput (M : StaticMarks μ X A) (i j : Role) (p : Cell × Cell) :
    Measurable (pairOutput (r := r) M i j p) :=
  (((M.measurable_mark _ _).comp measurable_fst).prodMk ((M.measurable_mark _ _).comp measurable_fst)).prodMk
    ((measurable_pi_apply _).comp measurable_snd.snd)

variable {Y : Type*} [MeasurableSpace Y]

def unitTaggedKernel (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y)
    (ho : ∀ p, Measurable (o p)) : Kernel (Ω × Probed r) Y :=
  Kernel.sum fun p => Kernel.piecewise ((measurableSet_unitHit D i j p).preimage measurable_fst)
    (Kernel.deterministic (o p) (ho p)) 0

instance (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y) (ho : ∀ p, Measurable (o p)) :
    IsSFiniteKernel (unitTaggedKernel D i j o ho) := by unfold unitTaggedKernel; infer_instance

theorem unitTaggedKernel_apply (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y)
    (ho : ∀ p, Measurable (o p)) (u : Ω × Probed r) :
    unitTaggedKernel D i j o ho u = Measure.sum fun p : unitHits (X u.1) i j => Measure.dirac (o p u) := by
  ext s hs
  rw [unitTaggedKernel,Kernel.sum_apply' _ _ hs,Measure.sum_apply _ hs,tsum_subtype (unitHits (X u.1) i j) (fun p => Measure.dirac (o p u) s)]
  apply tsum_congr; intro p; rw [Kernel.piecewise_apply]; by_cases h : p ∈ unitHits (X u.1) i j
  · simp only [mem_preimage,mem_ofPred_eq,if_pos h,Kernel.deterministic_apply,indicator_of_mem h]
  · simp only [mem_preimage,mem_ofPred_eq,if_neg h,indicator_of_notMem h,zero_apply,Measure.coe_zero,Pi.zero_apply]

abbrev unitCrossKernel (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) : Kernel (Ω × Probed r) (PairOutput (A i) (A j)) :=
  unitTaggedKernel D i j (pairOutput M i j) (measurable_pairOutput M i j)

/-- Restatement indexed by the product of the two *whole* role lists. -/
theorem unitTaggedKernel_apply_reps (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y)
    (ho : ∀ p, Measurable (o p)) (u : Ω × Probed r) : unitTaggedKernel D i j o ho u =
    Measure.sum fun p : RoleRep (X u.1) i × RoleRep (X u.1) j =>
      if flagPoint (X u.1) (p.1,i) (p.2,j) ∈ crossSquare 1 then Measure.dirac (o (p.1,p.2) u) else 0 := by
  ext s hs
  rw [unitTaggedKernel_apply,Measure.sum_apply _ hs,Measure.sum_apply _ hs]
  let Rp := RoleRep (X u.1) i × RoleRep (X u.1) j
  let S : Set Rp := {p | flagPoint (X u.1) (p.1,i) (p.2,j) ∈ crossSquare 1}
  let e : unitHits (X u.1) i j ≃ S := {
    toFun := fun p => ⟨(⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2.1⟩),p.2.2.2⟩
    invFun := fun p => ⟨(p.1.1,p.1.2),p.1.1.2,p.1.2.2,p.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← e.symm.tsum_eq]
  change (∑' p : S, Measure.dirac (o (p.1.1,p.1.2) u) s) = _
  rw [tsum_subtype S (fun p => Measure.dirac (o (p.1,p.2) u) s)]
  apply tsum_congr; intro p; by_cases hp : p ∈ S
  · rw [indicator_of_mem hp,if_pos (show flagPoint _ _ _ ∈ crossSquare 1 from hp)]
  · rw [indicator_of_notMem hp,if_neg (show ¬flagPoint _ _ _ ∈ crossSquare 1 from hp)]; rfl

def unitCount (x : Code) (i j : Role) : ℝ≥0∞ := Measure.count (unitHits x i j)

theorem unitTaggedKernel_mass (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y)
    (ho : ∀ p, Measurable (o p)) (u : Ω × Probed r) : unitTaggedKernel D i j o ho u univ = unitCount (X u.1) i j := by
  rw [unitTaggedKernel_apply,Measure.sum_apply _ MeasurableSet.univ,unitCount,Measure.count_apply (Set.to_countable _).measurableSet]
  simp only [measure_univ,ENNReal.tsum_one,encard]

theorem measurable_unitCount (D : IsDrawing μ gap X) (i j : Role) : Measurable (fun z => unitCount (X z) i j) := by
  let a : Probed 0 := (finite 0,fun _ => (finite 0,finite 0))
  let o (_ : Cell × Cell) (_ : Ω × Probed 0) := ()
  simp_rw [← unitTaggedKernel_mass D i j o (fun _ => measurable_const) (_,a)]
  exact (((unitTaggedKernel D i j o (fun _ => measurable_const)).measurable_coe MeasurableSet.univ).comp
    (measurable_id.prodMk (measurable_const (a := a))))

theorem ae_unitCount (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) : ∀ᵐ z ∂μ,
    unitCount (X z) i j = crossing (M.speed i) (M.speed j) (M.kernel D i z) (M.kernel D j z) (crossSquare 1 ×ˢ univ) := by
  let a : Probed 0 := (finite 0,fun _ => (finite 0,finite 0))
  filter_upwards [M.speed_eq] with z hz
  rw [← unitTaggedKernel_mass D i j (pairOutput M i j) (measurable_pairOutput M i j) (z,a),unitTaggedKernel_apply_reps,
    M.kernel_apply,M.kernel_apply,crossing_sum_dirac (M.measurable_speed i) (M.measurable_speed j),
    Measure.sum_apply _ MeasurableSet.univ,Measure.sum_apply _ ((measurableSet_crossSquare _).prod MeasurableSet.univ)]
  apply tsum_congr; intro p
  rw [Measure.dirac_apply' _ ((measurableSet_crossSquare _).prod MeasurableSet.univ)]
  simp only [crossMap,hz _ _ p.1.property.1,hz _ _ p.2.property.1,flagPoint]
  split_ifs with h
  · simp [indicator,h]
  · simp [indicator,h]

theorem unitCount_moment [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (D : IsDrawing μ gap X)
    (M : StaticMarks μ X A) (i j : Role) (hij : i ≠ j) : (∫⁻ z, unitCount (X z) i j ∂μ) < ∞ := by
  rw [lintegral_congr_ae (ae_unitCount D M i j)]
  exact (M.isStripKernel D i).cross_local_moment (M.isStripKernel D j) (M.transverse_of_ne i j hij) D.erg
    (fun p hp => ((crossSquare_bounded 1).choose_spec p.1 hp.1).le)

end
end E101.Model
