import Submission.E101.Model.SceneSampleLimit

/-! # Local kernel API for further disintegration

These projections and event formulas do not assume a constant chart or
perform any disintegration of the two readouts given the static marks.
-/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Filter Set Radial
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ} {r : ℕ}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

/-- Forget fields from any richer observation of these very same indices. -/
theorem unitTaggedKernel_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (D : IsDrawing μ gap X)
    (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y) (ho : ∀ p, Measurable (o p)) (f : Y → Z) (hf : Measurable f) :
    (unitTaggedKernel D i j o ho).map f = unitTaggedKernel D i j (fun p => f ∘ o p) (fun p => hf.comp (ho p)) := by
  apply DFunLike.ext; intro u
  simp only [Kernel.map_apply _ hf,unitTaggedKernel_apply,Measure.map_sum hf.aemeasurable,Measure.map_dirac' hf,Function.comp_apply]

/-- Dropping the probes recovers the concrete unnormalized square count of
`Stationary.Cross`, independently of the radial point and tag array. -/
theorem ae_unitCrossKernel_fst (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) : ∀ᵐ z ∂μ,
    ∀ a : Probed r, (unitCrossKernel D M i j (z,a)).fst = squareMarks 1 (crossing (M.speed i) (M.speed j) (M.kernel D i z) (M.kernel D j z)) := by
  classical
  filter_upwards [M.speed_eq] with z hz a
  ext T hT
  rw [Measure.fst_apply hT,squareMarks_apply _ _ hT,M.kernel_apply,M.kernel_apply,crossing_sum_dirac (M.measurable_speed i) (M.measurable_speed j),
    unitTaggedKernel_apply_reps,Measure.sum_apply _ (hT.preimage measurable_fst),Measure.sum_apply _ ((measurableSet_crossSquare _).prod hT)]
  apply tsum_congr; intro p
  simp only [Measure.dirac_apply' _ ((measurableSet_crossSquare _).prod hT),crossMap,hz _ _ p.1.2.1,hz _ _ p.2.2.1,flagPoint,Set.indicator,pairOutput,mem_prod,Pi.one_apply]
  split_ifs <;> simp_all [Measure.dirac_apply' _ (hT.preimage measurable_fst),Set.indicator]

/-- The actual local clock relation, simultaneously at every pair emitted by
any of the six unordered (or twelve ordered) two-role samplers. -/
theorem ActualReads.unitHits {F : ProfileFrame Ω r} {κ : Kernel Plane (Ω × Probed r)} (h : ActualReads F X κ)
    (M : StaticMarks μ X A) (base : ∀ᵐ q ∂volume, (κ q).fst = μ) : ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q,
    ∀ i j, i ≠ j → ∀ p ∈ unitHits (X u.1) i j, FlagReads F X u.1 u.2 (p.1,i) (p.2,j) := by
  filter_upwards [h,base] with q hq hb
  filter_upwards [hq,(show MeasurePreserving Prod.fst (κ q) μ from ⟨measurable_fst,hb⟩).quasiMeasurePreserving.ae M.speed_eq] with u hu hs i j ne p hp
  apply hu; rw [← hs _ i hp.1.1,← hs _ j hp.2.1.1]; exact M.transverse_of_ne i j ne _ _

/-- Eventwise version: the exceptional spatial set does not depend on the
measurable event (which may mix all four coordinates). -/
theorem SameCrossings.events {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {κ : Kernel Plane (Ω × Probed r)}
    {L : ∀ i, Kernel (ℝ × A i) JetSample.Jet} [∀ i, IsMarkovKernel (L i)] (h : SameCrossings D M κ L) :
    ∀ᵐ q ∂volume, ∀ i j, i ≠ j → ∀ T : Set (PairOutput (A i) (A j)), MeasurableSet T →
      (∫⁻ u, unitCrossKernel D M i j u T ∂κ q) = ∫⁻ ab, roleScalars M L i j (q,ab) (Prod.mk ab ⁻¹' T) ∂roleProduct D M i j := by
  filter_upwards [h] with q hq i j ne T hT
  rw [← Measure.bind_apply hT (unitCrossKernel D M i j).aemeasurable,hq i j ne,wholeCrossKernel_apply,Measure.compProd_apply hT]; rfl

end
end E101.Model
