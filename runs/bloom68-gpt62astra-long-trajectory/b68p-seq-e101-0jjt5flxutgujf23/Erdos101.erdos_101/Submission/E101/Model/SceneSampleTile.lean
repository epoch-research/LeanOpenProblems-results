import Submission.E101.Model.SceneSampleScenery

/-! # Exact finite comparison with the evaluated macro list

There are no continuity assumptions in this identity of measures. Only the
spatial coordinate is forgotten, *after* restricting the finite sampler to
the rational window. The condition `FloorWindow` is eventually exact on the
fixed factorial scales, for every such window separately.
-/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Radial Filter Set
open scoped ENNReal Topology Classical ProbabilityTheory BoundedContinuousFunction
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ} {r : ℕ}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

def forgetSite {Y Z : Type*} (u : JetSample.Observation Y Z JetSample.Scalar JetSample.Scalar) : PairOutput Y Z := (u.1.2,u.2)

@[fun_prop] theorem measurable_forgetSite {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] :
    Measurable (@forgetSite Y Z) := measurable_fst.snd.prodMk measurable_snd

@[fun_prop] theorem continuous_forgetSite {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] :
    Continuous (@forgetSite Y Z) := continuous_fst.snd.prodMk continuous_snd

abbrev labSample (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (R : ℝ) (i j : Role) :=
  JetSample.sample (M.speed i) (M.speed j) (labList M F z c R i) (labList M F z c R j)

theorem ae_unit_from_lab (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∀ᵐ z ∂μ, ∀ c g i j, i ≠ j → unitCrossKernel D M i j (frozenAt F X z c g) =
      Measure.sum fun p : RepPair (X z) i j => if floorSite (repPoint p) = g then Measure.dirac (repOutput M F z c i j p) else 0 := by
  filter_upwards [ae_reindex_pairs D M F phys] with z hz c g i j ne
  obtain ⟨e,he⟩ := hz g i j ne
  rw [unitTaggedKernel_apply_reps,← Measure.sum_comp_equiv e]
  congr 1; funext p
  change RepPair (X (g +ᵥ z)) i j at p
  change (if repPoint p ∈ crossSquare 1 then Measure.dirac _ else 0) = if floorSite (repPoint (e p)) = g then _ else _
  rw [(he p).1,sub_mem_unit_iff,(he p).2]
  split_ifs <;> rfl

private theorem sum_tiles {T Y : Type*} [MeasurableSpace Y] (P : T → Plane) (o : T → Y) (R : ℝ) (hR : 0 < R) (W : Window) (h : FloorWindow W R) :
    (∑ k ∈ Finset.range (W.width R), ∑ l ∈ Finset.range (W.height R), Measure.sum fun p =>
        if floorSite (P p) = W.site R k l then Measure.dirac (o p) else 0) =
      Measure.sum fun p => if ((P p).1/R,(P p).2/R) ∈ W.region then Measure.dirac (o p) else 0 := by
  ext s hs
  simp only [Measure.finsetSum_apply,Measure.sum_apply _ hs,apply_ite (fun m : Measure Y => m s),Measure.coe_zero,Pi.zero_apply]
  simp_rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr; intro p; exact site_sum_eq W R hR (P p) h _

/-- Scenery corner measure of all actual unit-cell tags is the macro observed
measure, exactly, including boundary crossings, with mass `1/R²` per pair. -/
theorem ae_tile_wholeList (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∀ᵐ z ∂μ, ∀ c i j, i ≠ j → ∀ R, 0 < R → ∀ W, FloorWindow W R →
    ((labSample M F z c R i j).restrict (JetSample.region W.region)).map forgetSite =
      (mass R : ℝ≥0∞) • ∑ k ∈ Finset.range (W.width R), ∑ l ∈ Finset.range (W.height R),
        unitCrossKernel D M i j (frozenAt F X z c (W.site R k l)) := by
  filter_upwards [M.speed_eq,ae_unit_from_lab D M F phys] with z hz hmic c i j ne R hR W hW
  have hWr : MeasurableSet W.region := measurableSet_rect ..
  simp_rw [hmic c _ i j ne]
  rw [sum_tiles _ _ R hR W hW,labSample,JetSample.sample_wholeList (M.measurable_speed i) (M.measurable_speed j) hR,
    Measure.restrict_smul,Measure.map_smul,Measure.restrict_sum _ (JetSample.measurableSet_region hWr),
    Measure.map_sum measurable_forgetSite.aemeasurable]
  have mass' : (mass R : ℝ≥0∞) = (ENNReal.ofReal R⁻¹)^2 := by
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_pow (inv_nonneg.mpr hR.le)]; rfl
  rw [mass']; congr 1; congr 1; funext p
  let b := JetSample.labPair (M.speed i) (M.speed j) R (labWire M F z c i p.1) (labWire M F z c j p.2)
  have pt : b.1.1 = ((repPoint p).1/R,(repPoint p).2/R) := by
    dsimp [b,JetSample.labPair,labWire,repPoint,flagPoint]; rw [hz _ _ p.1.2.1,hz _ _ p.2.2.1]
  have ob : forgetSite b = repOutput M F z c i j p := by
    dsimp [b,JetSample.labPair,labWire,forgetSite,repOutput,pairOutput,actualSeed,flagPoint,ProfileFrame.atTime]
    rw [hz _ _ p.1.2.1,hz _ _ p.2.2.1]
  change ((Measure.dirac b).restrict (JetSample.region W.region)).map forgetSite = _
  rw [restrict_dirac' (JetSample.measurableSet_region hWr)]
  have e : b ∈ JetSample.region W.region ↔ ((repPoint p).1/R,(repPoint p).2/R) ∈ W.region := by change b.1.1 ∈ W.region ↔ _; rw [pt]
  split_ifs with h hh hh
  · rw [Measure.map_dirac' measurable_forgetSite,ob]
  · exact (hh (e.mp h)).elim
  · exact (h (e.mpr hh)).elim
  · exact Measure.map_zero _

end
end E101.Model
