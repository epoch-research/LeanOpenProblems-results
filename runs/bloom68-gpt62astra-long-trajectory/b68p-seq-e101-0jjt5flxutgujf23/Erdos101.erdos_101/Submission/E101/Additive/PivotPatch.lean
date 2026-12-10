import Submission.E101.Additive.PivotModel

/-! Exact promotion for a finite gluing of actual cores. The only remaining
linear input here is an outer **signal** test (that compatible private
parameters have zero defect), not an assumption on a derivative or on
nearby realizations. Repeated packets are imposed as equalities of whole
charts. Adding more coincidences to the redraw only restricts the conclusion. -/
noncomputable section
namespace E101.Terminal.Pivot
open Role LinearMap Filter Set Topology
variable {I : Type} [Fintype I]

/-- Private labels with equal starts carry the same redraw. -/
def Agrees (p : I → Point ℝ) (v : I → State) := ∀ i j r, Shared (p i) (p j) r → v i r = v j r

def compatible (p : I → Point ℝ) : Submodule ℝ (I → Parameters) where
  carrier := {w | ∀ i j r, Shared (p i) (p j) r → params (p i) r (w i) = params (p j) r (w j)}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv i j r hs; simp only [Pi.add_apply,map_add,hu i j r hs,hv i j r hs]
  smul_mem' := by intro a v hv i j r hs; simp only [Pi.smul_apply,map_smul,hv i j r hs]

def Pinned (p : I → Point ℝ) := ∀ w : compatible p, ∀ i, ordinary (w.val i)

private def glueMap (p : I → Point ℝ) : (I → State) →ₗ[ℝ] (I → I → State) := by
  classical
  exact LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.pi fun r =>
    if Shared (p i) (p j) r then
      (LinearMap.proj (φ := fun r => Fin (2*r.count) → ℝ) r).comp (LinearMap.proj (R := ℝ) (φ := fun _ : I => State) i - LinearMap.proj j) else 0

omit [Fintype I] in
private theorem glue_zero (p : I → Point ℝ) (v) : glueMap p v = 0 ↔ Agrees p v := by
  classical
  constructor
  · intro e i j r hs; have H := congrFun (congrFun (congrFun e i) j) r
    simpa [glueMap,hs,sub_eq_zero] using H
  · intro H; funext i j r; by_cases hs : Shared (p i) (p j) r
    · simp [glueMap,hs,H i j r hs]
    · simp [glueMap,hs]

private def eqPatch (p : I → Point ℝ) (v : I → State) := (fun i => incidences (p i) (v i), glueMap p v)
private def jacPatch (p : I → Point ℝ) := (LinearMap.pi fun i => (jac (p i)).comp (LinearMap.proj i)).prod (glueMap p)
private theorem der_eqPatch (p : I → Point ℝ) :
    HasStrictFDerivAt (eqPatch p) (jacPatch p).toContinuousLinearMap 0 := by
  have a := hasStrictFDerivAt_pi.mpr (fun i : I => (incidence_derivative (p i)).comp (0 : I → State)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => State) i).hasStrictFDerivAt)
  exact a.prodMk (glueMap p).toContinuousLinearMap.hasStrictFDerivAt

private def part (p : I → Point ℝ) (i : I) := (LinearMap.proj i).comp (compatible p).subtype
private def modelPatch (p : I → Point ℝ) (w : compatible p) := fun i => draw (p i) (w.val i)
private def linPatch (p : I → Point ℝ) := LinearMap.pi fun i => (profiles (p i)).comp (part p i)
private theorem der_modelPatch (p : I → Point ℝ) : HasStrictFDerivAt (modelPatch p) (linPatch p).toContinuousLinearMap 0 := by
  apply hasStrictFDerivAt_pi''; intro i
  exact (draw_derivative (p i)).comp 0 (part p i).toContinuousLinearMap.hasStrictFDerivAt

omit [Fintype I] in
private theorem patch_tangent (p : I → Point ℝ) (h : ∀ i, Regular (p i)) :
    (jacPatch p).ker ≤ (linPatch p).range := by
  intro v hv
  have J : ∀ i, jac (p i) (v i) = 0 := fun i => congrFun (congrArg Prod.fst hv) i
  have G := (glue_zero p v).mp (congrArg Prod.snd hv)
  choose w hw using fun i => (unique_parameters (h i) (J i)).exists
  have good : w ∈ compatible p := by
    intro i j r hs; exact shared_unique (h i) hs (by rw [hw,hw]; exact G i j r hs)
  exact ⟨⟨w,good⟩,funext hw⟩

omit [Fintype I] in
private theorem model_agrees (p : I → Point ℝ) (w : compatible p) : Agrees p (modelPatch p w) := by
  intro i j r hs; have e := w.property i j r hs
  have v : profiles (p i) (w.val i) r = profiles (p j) (w.val j) r := by
    change (matrix (p i) (packet r)).mulVec (params (p i) r _) = (matrix (p j) (packet r)).mulVec (params (p j) r _); rw [hs.packet,e]
  funext n; simp [modelPatch,draw,v,normFactor,shift,e,sum5,hs.phi]

/-- Every sufficiently close simultaneous realization has an exact chart-safe
model, not just the same tangent space. The parameters can then be used in
`homogeneous_eq` on every private slot. -/
theorem local_pinned (p : I → Point ℝ) (h : ∀ i, Regular (p i)) (pin : Pinned p) :
    ∀ᶠ v in 𝓝 (0 : I → State), Agrees p v → (∀ i, incidences (p i) (v i) = 0) →
      ∃ w : compatible p, (∀ i, chartOK (p i) (w.val i)) ∧ ∀ i, draw (p i) (w.val i) = v i := by
  classical
  let ok (w : compatible p) := ∀ i, chartOK (p i) (w.val i)
  have near : ∀ᶠ w in 𝓝 (0 : compatible p), ok w := eventually_all.mpr fun i =>
    ((part p i).toContinuousLinearMap.continuous.tendsto 0) (chart_near (p i))
  have ok0 : ok 0 := mem_of_mem_nhds near
  let safe (w : compatible p) := if ok w then modelPatch p w else 0
  have he : modelPatch p =ᶠ[𝓝 0] safe := near.mono fun w hw => (if_pos hw).symm
  have base : safe 0 = 0 := by rw [show safe 0 = modelPatch p 0 from if_pos ok0]; funext i; exact draw_zero _
  have sol : ∀ᶠ w in 𝓝 (0 : compatible p), eqPatch p (safe w) = eqPatch p (safe 0) := by
    filter_upwards [near,he] with w hw eqn
    rw [base,← eqn]; apply Prod.ext
    · funext i; exact (draw_exact _ _ (pin w i) (hw i)).trans (incidences_origin _).symm
    · change glueMap p _ = glueMap p 0; rw [map_zero]; exact (glue_zero ..).mpr (model_agrees p w)
  have prom := local_of_tangent (p := 0) (f := eqPatch p) (model := safe) (J := (jacPatch p).toContinuousLinearMap)
    (by rw [base]; exact der_eqPatch p) ((der_modelPatch p).congr_of_eventuallyEq he) (patch_tangent p h) sol
  rw [base] at prom
  filter_upwards [prom] with v hv; intro agree eqn
  obtain ⟨w,hw⟩ := hv (Prod.ext (funext fun i => (eqn i).trans (incidences_origin _).symm)
    (((glue_zero ..).mpr agree).trans (map_zero _).symm))
  by_cases pass : ok w
  · exact ⟨w,pass,fun i => congrFun ((if_pos pass).symm.trans hw) i⟩
  · have z : v = 0 := hw.symm.trans (if_neg pass)
    exact ⟨0,ok0,fun i => by rw [z]; exact draw_zero _⟩

end E101.Terminal.Pivot
