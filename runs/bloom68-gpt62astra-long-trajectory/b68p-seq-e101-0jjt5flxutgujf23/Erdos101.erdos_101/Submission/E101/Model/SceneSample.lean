import Submission.E101.Model.SceneSampleLocal

/-!
# Two samplers of the same unmarked pair

`E101.Model.exists_sceneSample` is the joint pathwise endpoint. Use an
arbitrary compact macro tag and a countable family of extra tests as for
`Scenery.exists_frozen_scenery` (use `Unit` and `Empty` if not needed).
`SceneSampleLimit.extra` is on the literal corner laws of `frozenAt`, not
on a new sample or a separately extracted marginal.

* The preliminary `t` works a.e. for all roles and every real bounded
  offset slab (`StaticOffsets.tests`, before choosing seeds). In a good base
  sample any sequence of finite frame coefficients admits a further common
  extraction. At scale `factorialScale (t n)` the **one** coefficient `c n`
  fills `actualSeed` using both affine evaluations at each actual crossing.
* `SceneSampleLimit.reads` is `ActualReads`: a.e. `q`, almost surely under
  `κ q`, **all** transverse flag pairs satisfy `Radial.PairReads` for their
  two actual local evaluations. There is no division at a blind direction.
* `SceneSampleLimit.same` is `SameCrossings`: a.e. `q`, for all distinct
  ordered roles, `unitCrossKernel D M i j ∘ₘ κ q = wholeCrossKernel D M L i j q`.
  Use `wholeCrossKernel_apply` to get the compProd over the Jacobian-weighted
  role product; `JetSample.scalarKernel_apply` identifies its scalar kernel.
  `SameCrossings.events` gives its iterated-integral formula for arbitrary
  joint measurable events, and `ActualReads.unitHits` specializes support to
  the kernel indices. This is not just passage on continuity sets. The
  local kernel itself counts indices, not marked sites, in `[0,1)²`.
* `lists` and `pairs` retain the actual whole-list weak limits in the given
  Polish topologies. The static spaces need not be compact and their speed
  maps need only be Borel. No constant-chart hypothesis occurs here.

With `Model/Probe` and the Stationary sampler imports built, from `kernel/`:
```
./build.sh E101/Model/SceneSample{Basic,Kernel,Names,Window,Identify,Test,Scenery,Static,Tile,Law,Limit,Local,,Audit}
```
-/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Filter TopologicalSpace
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Code} {gap : ℝ} {r : ℕ} {A : Role → Type*}
  [∀ i, MeasurableSpace (A i)] [T : ∀ i, TopologicalSpace (A i)] [P : ∀ i, PolishSpace (A i)] [bA : ∀ i, BorelSpace (A i)]
  {B J : Type*} [TopologicalSpace B] [MetrizableSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Countable J]

private def onFiner {Y : Type*} {t t' : TopologicalSpace Y} (h : t' ≤ t) (f : @BoundedContinuousFunction Y ℝ t _) :
    @BoundedContinuousFunction Y ℝ t' _ := @BoundedContinuousFunction.compContinuous Y ℝ t _ Y t' f (@ContinuousMap.mk Y Y t' t id (@continuous_id_of_le Y t' t h))

/-- No continuity assumption on the Borel speed observable: refine the Polish
presentation just for the macro extraction, then pass the weak limits back
to the caller's original topology. The measures and all the fiber/base tests
are unchanged during this proof. -/
theorem exists_sceneSample (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r)
    (phys : F.Physical μ X) (tag : C(Plane,B)) (E : J → Ω → C(B × Probed r,ℝ)) (hE : ∀ k, Integrable (E k) μ) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ z ∂μ, (∀ i, StaticOffsets D M (factorialScale ∘ t) z i) ∧
      ∀ c : ℕ → Coeff r, ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ L,
        SceneSampleLimit D M F (factorialScale ∘ t) z c s κ L tag E := by
  choose T' leT hc P' using fun i => (M.measurable_speed i).exists_continuous
  have bA' (i) : @BorelSpace (A i) (T' i) _ := ⟨(bA i).measurable_eq.trans (borel_eq_borel_of_le (P' i) (P i) (leT i)).symm⟩
  obtain ⟨t,ht,H⟩ := @exists_sceneSample_of_continuous Ω _ _ μ X gap r A _ T' P' bA' J B _ _ _ _ _ _ _ _ _ D M F phys hc tag E hE
  refine ⟨t,ht,?_⟩; filter_upwards [H] with z hz
  have htop i := TopologicalSpace.prod_mono (le_refl (inferInstance : TopologicalSpace ℝ)) (leT i)
  refine ⟨fun i => ?_,fun c => ?_⟩
  · obtain ⟨fin,tests⟩ := hz.1 i
    exact @StaticOffsets.mk Ω _ _ μ X gap A _ T D M _ z i fin (fun a b f => tests a b (onFiner (htop i) f))
  obtain ⟨s,hs,κ,L,h⟩ := hz.2 c
  obtain ⟨hsp,hj,hstat,hr,he,hl,hp,hc⟩ := h
  refine ⟨s,hs,κ,L,?_⟩
  refine @SceneSampleLimit.mk Ω _ _ μ X gap r A _ T P bA J B _ D M F (factorialScale ∘ t) z c s κ L tag E hsp hj hstat hr he (fun i a b f => ?_) (fun i j ne U hU => ?_) hc
  · exact hl i a b (onFiner (TopologicalSpace.prod_mono (htop i) (le_refl _)) f)
  · obtain ⟨hf,hf',hweak⟩ := hp i j ne U hU
    let _ : ∀ k, TopologicalSpace (A k) := T
    let _ : ∀ k, BorelSpace (A k) := bA
    let _ : ∀ k, PolishSpace (A k) := P
    constructor
    · exact hf
    · exact hf'
    · intro f; exact hweak (onFiner (TopologicalSpace.prod_mono
        (TopologicalSpace.prod_mono (le_refl _) (TopologicalSpace.prod_mono (leT i) (leT j))) (le_refl _)) f)

end
end E101.Model
