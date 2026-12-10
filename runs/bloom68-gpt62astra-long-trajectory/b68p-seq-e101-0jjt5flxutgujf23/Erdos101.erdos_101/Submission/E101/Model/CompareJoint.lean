import Submission.E101.Model.CompareKernel
import Submission.E101.Model.SceneSampleLocal

/-! # The unit-cell joint law and its two projections

The richer observation uses exactly `SceneSample`'s `unitTaggedKernel`. On
forgetting tags the counting mask and marks depend only on the base. On
forgetting the coefficient one gets the literal kernel used in `SameCrossings`.
-/
namespace E101.Model
open Process Stationary MeasureTheory ProbabilityTheory E101.Bundle Radial Set
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {r b : ℕ} {M : StaticMarks μ X A}
  {φ : ∀ i, A i → Coeff b} {F : ProfileFrame Ω r} (D : IsDrawing μ gap X) (C : ConstantChart M φ F)

/-- One conditional counting kernel, retaining both the constant coefficient
and the two *actual* tags. Finiteness is not required at every scenery point. -/
abbrev unitArrayKernel (i j : Role) :=
  unitTaggedKernel D i j (crossArrayEntry C i j) (measurable_crossArrayEntry C i j)

theorem unitArrayKernel_comp (i j : Role) (P : Measure (Ω × Probed r)) :
    unitArrayKernel D C i j ∘ₘ P = crossArrayMeasure C i j (fun z => unitHits (X z) i j) P := by
  apply Measure.bind_congr_right
  exact ae_of_all _ fun u => unitTaggedKernel_apply ..

/-- The tags projection is the unaltered `SceneSample` counting kernel. -/
theorem unitArrayKernel_map_tags (i j : Role) :
    (unitArrayKernel D C i j).map (Prod.map id Prod.snd) = unitCrossKernel D M i j :=
  unitTaggedKernel_map D i j _ _ _ (measurable_id.prodMap measurable_snd)

/-- Projecting the rich law commutes with taking its scenery mean. In
particular *any* proved identification of the whole mixed mark+tag measure
can be used here. -/
theorem unitArray_tags (i j : Role) (P : Measure (Ω × Probed r)) :
    (unitArrayKernel D C i j ∘ₘ P).map (Prod.map id Prod.snd) = unitCrossKernel D M i j ∘ₘ P := by
  rw [Measure.map_comp _ _ (measurable_id.prodMap measurable_snd),unitArrayKernel_map_tags]

/-- Scenery-free kernel of static pairs in the receiving cell. The auxiliary
zero-dimensional probe is immaterial: `unitStaticKernel_apply` has no fiber. -/
def unitStaticKernel (M : StaticMarks μ X A) (i j : Role) : Kernel Ω (A i × A j) :=
  (unitCrossKernel (r := 0) D M i j).fst.comap (fun z => (z,(finite 0,fun _ => (finite 0,finite 0))))
    (measurable_id.prodMk measurable_const)

instance (M : StaticMarks μ X A) (i j : Role) : IsSFiniteKernel (unitStaticKernel D M i j) := by
  unfold unitStaticKernel; infer_instance

theorem unitStaticKernel_apply (i j : Role) (z : Ω) : unitStaticKernel D M i j z =
    Measure.sum fun p : unitHits (X z) i j => Measure.dirac (M.mark z p.1.1 i,M.mark z p.1.2 j) := by
  rw [unitStaticKernel,Kernel.comap_apply,Kernel.fst_apply,unitTaggedKernel_apply,Measure.map_sum measurable_fst.aemeasurable]
  simp only [Measure.map_dirac' measurable_fst,pairOutput]

/-- This step uses the ergodic *crossing mean*, not independence of the two
role populations in the drawing. -/
theorem unitStaticKernel_mean [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (i j : Role) (ne : i ≠ j) :
    unitStaticKernel D M i j ∘ₘ μ = roleProduct D M i j := by
  calc _ = crossMarkMean μ (M.kernel D i) (M.kernel D j) (M.speed i) (M.speed j) :=
         Measure.bind_congr_right <| (ae_unitCrossKernel_fst (r := 0) D M i j).mono fun _ h => h _
       _ = _ := (M.isStripKernel D i).crossMarkMean_eq (M.isStripKernel D j) (M.transverse_of_ne i j ne) D.erg

/-- Base-only counting with the coefficient carried through unchanged. -/
theorem unitArrayKernel_map_coeff (i j : Role) : (unitArrayKernel D C i j).map (Prod.map id Prod.fst) =
    (unitStaticKernel D M i j ∥ₖ Kernel.id).comap C.takePair C.measurable_takePair := by
  apply DFunLike.ext; intro u
  rw [Kernel.map_apply _ (measurable_id.prodMap measurable_fst),unitTaggedKernel_apply,
    Kernel.comap_apply,Kernel.parallelComp_apply,Kernel.id_apply,Measure.prod_dirac,unitStaticKernel_apply]
  simp only [Measure.map_sum (measurable_id.prodMap measurable_fst).aemeasurable,
    Measure.map_sum measurable_prodMk_right.aemeasurable,Measure.map_dirac' (measurable_id.prodMap measurable_fst),
    Measure.map_dirac' measurable_prodMk_right]
  rfl

/-- The mixed static+coefficient marginal. The right side is the *weighted*
product of static marks times `k`; no normalization by the sample count. -/
theorem unitArray_coeff [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (i j : Role) (ne : i ≠ j)
    {P : Measure (Ω × Probed r)} {k : Measure (Fiber (Coeff b))} [SFinite k] (h : ConstantMarginalAt C P k) :
    (unitArrayKernel D C i j ∘ₘ P).map (Prod.map id Prod.fst) = (roleProduct D M i j).prod k := by
  rw [Measure.map_comp _ _ (measurable_id.prodMap measurable_fst),unitArrayKernel_map_coeff,
    ← Kernel.comp_deterministic_eq_comap,← Measure.comp_assoc,Measure.deterministic_comp_eq_map,
    h.takePair C,← Measure.prod_comp_left,unitStaticKernel_mean D i j ne]

/-- Only the two readings at an index actually counted by `unitHits` are
needed. Chart compatibility at all times may thus be used at its physical
crossing time, without intersecting uncountably many conull sets. -/
theorem unitArray_reads (mφ : ∀ i, Measurable (φ i)) (i j : Role)
    {P : Measure (Ω × Probed r)} {k : Measure (Fiber (Coeff b))} (base : P.fst = μ)
    (h : ConstantMarginalAt C P k)
    (localReads : ∀ᵐ u ∂P, ∀ p ∈ unitHits (X u.1) i j, FlagReads F X u.1 u.2 (p.1,i) (p.2,j)) :
    ∀ᵐ t ∂unitArrayKernel D C i j ∘ₘ P,
      PairReads (linearRead (φ i t.1.1)) (linearRead (φ j t.1.2)) t.2 := by
  have m := measurableSet_staticPairReads ((mφ i).comp measurable_fst) ((mφ j).comp measurable_snd)
  apply Measure.ae_comp_of_ae_ae m
  have hb : MeasurePreserving Prod.fst P μ := ⟨measurable_fst,base⟩
  filter_upwards [hb.quasiMeasurePreserving.ae C.reads,h.put_take C,localReads] with u hc hu hr
  rw [unitTaggedKernel_apply,Measure.ae_sum_iff]
  intro p
  apply (ae_dirac_iff m).mpr
  let f : Flag := (p.1.1,i)
  let g : Flag := (p.1.2,j)
  let t := (flagPoint (X u.1) f g).1
  have read := hr p p.2
  constructor
  · apply (hc f p.2.1.1 t _ _).mp
    simp only [crossArrayEntry,hu]; exact read.1
  · apply (hc g p.2.2.1.1 t _ _).mp
    simp only [crossArrayEntry,hu]; exact read.2

end
end E101.Model
