import Submission.E101.Model.GaugeChartLocus
import Submission.E101.Topology.RadialJoining

/-! # No outside charge: a constant-vector marginal over the original base

Invert the actual frame immersion *before* applying unipotent recurrence.
Both the finite and the oriented infinite parts are transported in the same
radial ball. Only the coefficient marginal is factored, not the pair tags.
-/
namespace E101.Model.GaugeField
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Radial Set Function
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}
  {S : GaugeSetup D M φ} {F : ProfileFrame Ω r} (G : GaugeField S F)

/-- Discard the tags and read the (compactified) polynomial in its deterministic coordinates. -/
def pull (u : Ω × Probed r) : Ω × Fiber S.E := (u.1,G.radialTake u.1 u.2.1)

@[fun_prop] theorem measurable_pull : Measurable G.pull :=
  measurable_fst.prodMk (G.measurable_radialTake.comp (measurable_fst.prodMk measurable_snd.fst))

private theorem pull_invariant (ν : Measure (Ω × Probed r)) (base : ν.fst = μ)
    (inv : ∀ g : Cell, MeasurePreserving ((probedCocycle F).shift g) ν ν) (hin : ∀ᵐ u ∂ν, u ∈ G.locus) :
    PairInvariant (Prod.map (((1,0):Cell) +ᵥ ·) (transport (GaugePoly.shift S.codes (1,0))))
      (Prod.map (((0,1):Cell) +ᵥ ·) (transport (GaugePoly.shift S.codes (0,1)))) (ν.map G.pull) := by
  have π : MeasurePreserving Prod.fst ν μ := ⟨measurable_fst,base⟩
  have comm (g : Cell) : G.pull ∘ (probedCocycle F).shift g =ᵐ[ν]
      Prod.map (g +ᵥ ·) (transport (GaugePoly.shift S.codes (g.1,g.2))) ∘ G.pull := by
    filter_upwards [π.quasiMeasurePreserving.ae (G.ae_radial_shift g),hin] with u cov hu
    refine Prod.ext rfl ?_
    have he := (cov (G.radialTake u.1 u.2.1)).trans (congrArg (transport (F.T g u.1)) ((G.mem_locus_iff_put_take u).mp hu))
    change G.radialTake (g +ᵥ u.1) (transport (F.T g u.1) u.2.1) = _
    rw [← he,G.radialTake_left]; rfl
  exact (PairInvariant.mk (inv (1,0)) (inv (0,1))).map_of_ae G.measurable_pull
    ((measurable_const_vadd _).prodMap (transport _).continuous.measurable)
    ((measurable_const_vadd _).prodMap (transport _).continuous.measurable)
    (by simpa only [Int.cast_one,Int.cast_zero] using comm (1,0))
    (by simpa only [Int.cast_one,Int.cast_zero] using comm (0,1))

/-- The kernel is one fixed Borel readback; no parameter or support is selected in `q`. -/
def constantKernel (κ : Kernel Plane (Ω × Probed r)) : Kernel Plane (Fiber (Coeff b)) :=
  κ.map (fun u => (constChart S).radialTake () (G.pull u).2)

omit [StandardBorelSpace Ω] in
private theorem measurable_param : Measurable ((constChart S).radialTake ()) :=
  (constChart S).measurable_radialTake.comp (measurable_const.prodMk measurable_id)

instance (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ] : IsMarkovKernel (G.constantKernel κ) :=
  Kernel.IsMarkovKernel.map κ ((measurable_param (S := S)).comp G.measurable_pull.snd)

/-- Inside-image classification. Physical frame transport is not claimed to be unipotent:
`Radial.unipotent_joining` is applied to the inverted joining on the symbol space. -/
theorem hasConstantMarginal (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ]
    (stat : StationaryOver κ μ (probedCocycle F)) (hin : G.Inside κ) :
    HasConstantMarginal G.constantChart κ (G.constantKernel κ) := by
  let J := constChart S
  let ins := J.radial ()
  let par := J.radialTake ()
  have mp : Measurable par := measurable_param
  let push (x : Ω × Fiber S.E) := (x.1,G.radial x.1 x.2)
  have mPush : Measurable push := measurable_fst.prodMk G.measurable_put
  filter_upwards [stat,hin] with q hq hi
  let ν := κ q
  let ξ := ν.map G.pull
  have : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map G.measurable_pull.aemeasurable
  have fst : ξ.fst = μ := (Measure.fst_map_prodMk (G.measurable_pull.snd)).trans hq.1
  have inv := G.pull_invariant ν hq.1 hq.2 hi
  obtain ⟨prodEq,fixed⟩ := unipotent_joining _ _ (GaugePoly.shift_nilpotent S.codes (1,0))
    (GaugePoly.shift_nilpotent S.codes (0,1)) ξ (fst.symm ▸ D.erg) inv
  have round : ins ∘ par =ᵐ[ξ.snd] id := by
    filter_upwards [fixed] with x hx
    have H : x ∈ range ins := by
      rw [show range ins = _ from J.radial_range ()]
      exact ⟨x.val.val 0,GaugePoly.const_of_fixed _ hx.1 hx.2⟩
    obtain ⟨c,rfl⟩ := H
    exact congrArg ins (J.radialTake_left () c)
  have marginal : (G.constantKernel κ) q = ξ.snd.map par := by
    change (κ.map (par ∘ fun a => (G.pull a).2)) q = _
    rw [Kernel.map_apply κ (mp.comp G.measurable_pull.snd)]
    change _ = (((κ q).map G.pull).map Prod.snd).map par
    rw [Measure.map_map mp measurable_snd,Measure.map_map (mp.comp measurable_snd) G.measurable_pull]; rfl
  have decomp : ξ = μ.prod (((G.constantKernel κ) q).map ins) := by
    rw [marginal,Measure.map_map ins.continuous.measurable mp,Measure.map_congr round,Measure.map_id]
    exact prodEq.trans (congrArg (fun m : Measure Ω => m.prod ξ.snd) fst)
  calc (κ q).map (fun u => (u.1,u.2.1)) = ξ.map push := by
        rw [show ξ.map push = ν.map (push ∘ G.pull) from Measure.map_map mPush G.measurable_pull]
        exact Measure.map_congr (hi.mono fun u h => Prod.ext rfl ((G.mem_locus_iff_put_take u).mp h).symm)
    _ = (μ.prod ((G.constantKernel κ) q)).map (fun u => (u.1,G.constantChart.put u.1 u.2)) := by
        rw [decomp,show μ.prod (((G.constantKernel κ) q).map ins) = (μ.prod ((G.constantKernel κ) q)).map (Prod.map id ins) by
          simpa only [Measure.map_id] using Measure.map_prod_map μ ((G.constantKernel κ) q) measurable_id ins.continuous.measurable,
          Measure.map_map mPush (measurable_id.prodMap ins.continuous.measurable)]
        rfl

end
end E101.Model.GaugeField
