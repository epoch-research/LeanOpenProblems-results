import Submission.E101.Model.GaugeChartScenery
import Submission.E101.Model.GaugeChartOutside

/-!
# Physical polynomial chart and no-outside classification

In `E101.Model`, set `S : GaugeSetup D M φ := ⟨mφ, span, aff⟩`. No topology
on the static marks or rigidity assumption on the local model is required.

* `S.E` is `QPoly.symbolSpace (codeSupport S.law)`. `S.subst`, `S.gens`,
  `S.covariant`, `S.ae_mem_full`, `S.ae_injective` are the geometric setup.
* `S.prepare hg U phys` adjoins the gauge to a physical frame, retaining both
  the physical frame and its chart. With an existing sum frame use
  `S.field_of_frames F hF`. For `G : GaugeField S F`, `G.represents` realizes
  all polynomial substitutions in `F`; `G.map`, `G.take`, `G.radial`, and
  `G.radialTake` are the ordinary and compactified Borel coordinate maps.
* `G.before_sampler` makes the alternative **before selecting seeds**. In the
  no-outside branch pass `h.stationary` (and `let _ := h.spatial`) from any
  `SceneSampleLimit` to obtain `HasConstantMarginal G.constantChart κ ...`
  for the original probed kernel. No fresh extraction or independence of
  auxiliary pair tags. `G.inside_iff` is the version for a single scenery.
* In the outside branch install `let _ := directionAction F` and
  `let _ := directionAction_measurable F`. `OutsideDirection.base`, `.erg`,
  `.drawing` and `.mem_notMem hF` give the ergodic drawing with its normalized
  coefficient. `F.rescale_direction` uses the same positive scalar on all
  slots; no vector rescaling theorem is presupposed here.
-/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Radial Set
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}

/-- Setup before the first sampler. `F` frames the sum, not the full motion space of a new drawing. -/
theorem GaugeSetup.prepare (S : GaugeSetup D M φ) (hg : 0 < gap) (U : ProfileFrame Ω r) (phys : U.Physical μ X) :
    ∃ d ≤ r + Module.finrank ℝ S.E, ∃ F : ProfileFrame Ω d,
      (F.Frames μ fun z => LinearMap.range (U.synth z) ⊔ S.gens.space z) ∧ F.Physical μ X ∧ Nonempty (GaugeField S F) := by
  obtain ⟨d,hd,F,frame,physical⟩ := S.exists_frame hg U phys
  exact ⟨d,hd,F,frame,physical,S.field_of_frames F frame⟩

namespace GaugeField
variable {S : GaugeSetup D M φ} {F : ProfileFrame Ω r} (G : GaugeField S F)

omit [StandardBorelSpace Ω] in
/-- Test inclusion directly on the synthesized (possibly boundary) coefficient vector.
The two tests agree on *all* states over each typical base; no scalar readback is needed. -/
theorem inside_iff_profiles (κ : Kernel Plane (Ω × Probed r)) (base : ∀ᵐ q ∂volume, (κ q).fst = μ) :
    G.Inside κ ↔ ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, F.synth u.1 u.2.1.val ∈ S.gens.space u.1 := by
  have eq : ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, u ∈ G.locus ↔ F.synth u.1 u.2.1.val ∈ S.gens.space u.1 := by
    filter_upwards [base] with q hq
    have π : MeasurePreserving Prod.fst (κ q) μ := ⟨measurable_fst,hq⟩
    filter_upwards [π.quasiMeasurePreserving.ae G.ae_range_iff] with u hu
    exact (G.mem_locus_iff u).trans (hu _)
  constructor <;> intro h
  · filter_upwards [eq,h] with q e hq using (e.and hq).mono fun _ ⟨iff,mem⟩ => iff.mp mem
  · filter_upwards [eq,h] with q e hq using (e.and hq).mono fun _ ⟨iff,mem⟩ => iff.mpr mem

/-- No probability or uniqueness conditions on a proposed marginal are needed for the converse. -/
theorem inside_of_hasConstantMarginal {κ : Kernel Plane (Ω × Probed r)} {K : Kernel Plane (Fiber (Coeff b))}
    (h : HasConstantMarginal G.constantChart κ K) : G.Inside κ := by
  let f (u : Ω × Probed r) : Ω × Fiber (Coeff r) := (u.1,u.2.1)
  let put (u : Ω × Fiber (Coeff b)) := (u.1,G.constantChart.put u.1 u.2)
  have hf : Measurable f := measurable_fst.prodMk measurable_snd.fst
  have hp : Measurable put := measurable_skewMap (b := id (α := Ω)) measurable_id G.constantChart.meas
  let T := {p : Ω × Fiber (Coeff r) | p.2 ∈ range (G.radial p.1)}
  have mT : MeasurableSet T := G.measurableSet_radialGraph
  filter_upwards [h] with q hq
  have full : ∀ᵐ p ∂(μ.prod (K q)).map put, p ∈ T := (ae_map_iff hp.aemeasurable mT).mpr
    (.of_forall fun u => ⟨(constChart S).radial () u.2,rfl⟩)
  have eq : (κ q).map f = (μ.prod (K q)).map put := hq
  exact ae_of_ae_map hf.aemeasurable (eq.symm ▸ full : ∀ᵐ p ∂(κ q).map f, p ∈ T)

theorem inside_iff (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ] (stat : StationaryOver κ μ (probedCocycle F)) :
    G.Inside κ ↔ ∃ K : Kernel Plane (Fiber (Coeff b)), IsMarkovKernel K ∧ HasConstantMarginal G.constantChart κ K :=
  ⟨fun h => ⟨G.constantKernel κ,inferInstance,G.hasConstantMarginal κ stat h⟩,
    fun ⟨_,_,h⟩ => G.inside_of_hasConstantMarginal h⟩

/-- A global alternative: extract the outside extension, or use the *one fixed chart* on all
subsequent probed sceneries. The spatial parameter kernel may still depend on the scenery. -/
theorem before_sampler : (∃ ν : ProbabilityMeasure (Ω × Directions r), OutsideDirection S F ν) ∨
    ∀ (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ], StationaryOver κ μ (probedCocycle F) →
      HasConstantMarginal G.constantChart κ (G.constantKernel κ) := by
  classical
  apply or_iff_not_imp_left.mpr; intro no κ _ stat
  exact G.hasConstantMarginal κ stat (by_contra fun bad => no (G.outside_of_not_inside κ stat bad))

end GaugeField
end
end E101.Model
