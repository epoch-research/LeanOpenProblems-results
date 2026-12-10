import Submission.TwinPlaneSheets

/-! # Plane partition: TwinPlaneWall -/
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Topology
namespace Erdos104.TwinPlane
theorem localHomeo_of_local_graph (S : Set (ℝ × ℝ)) (H : ∀ p ∈ S, ∃ g : ℝ → ℝ,
    Tendsto g (𝓝 p.1) (𝓝 p.2) ∧ (∀ᶠ t in 𝓝 p.1, (t,g t) ∈ S) ∧
    (∀ᶠ q in 𝓝 p, q ∈ S → g q.1 = q.2)) :
    IsLocalHomeomorph (fun a : S => a.val.1) := by
  let p : S → ℝ := fun a => a.val.1
  have hc : Continuous p := continuous_fst.comp continuous_subtype_val
  have ho : IsOpenMap p := by
    intro U hU
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨a, ha, rfl⟩
    obtain ⟨g,hg,hsg,-⟩ := H a a.prop
    have hv : Tendsto (fun x => (x,g x)) (𝓝 (p a)) (𝓝 a.val) := tendsto_id.prodMk_nhds hg
    filter_upwards [hv (hV.mem_nhds ha), hsg] with t ht hst
    exact ⟨⟨(t,g t),hst⟩, ht, rfl⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro a
  obtain ⟨g,-,-,hu⟩ := H a a.prop
  obtain ⟨V,hsub,hV,ha⟩ := mem_nhds_iff.mp hu
  let U := (Subtype.val : S → ℝ × ℝ) ⁻¹' V
  have hU : IsOpen U := hV.preimage continuous_subtype_val
  refine ⟨U,hU.mem_nhds ha,.of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val)
    ?_ (ho.domRestrict hU)⟩
  intro u v h
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext h
  calc u.val.val.2 = g (p u.val) := (hsub u.prop u.val.prop).symm
       _ = g (p v.val) := congrArg g h
       _ = v.val.val.2 := hsub v.prop v.val.prop
abbrev PlanePoly := MvPolynomial (Fin 2) ℝ
def xyEval (p : PlanePoly) (q : ℝ × ℝ) : ℝ := eval ![q.1,q.2] p
private theorem contDiff_xy (p : PlanePoly) : ContDiff ℝ 1 (xyEval p) := by
  change ContDiff ℝ 1 (fun q : ℝ × ℝ => eval ![q.1,q.2] p)
  induction p using MvPolynomial.induction_on with
  | C r => simpa using (contDiff_const (𝕜 := ℝ) (c := r) (E := ℝ × ℝ) (n := 1))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · simpa using hp.mul (contDiff_fst (E := ℝ) (F := ℝ))
    · simpa using hp.mul (contDiff_snd (E := ℝ) (F := ℝ))
private theorem hasDerivAt_fiber (p : PlanePoly) (q : ℝ × ℝ) :
    HasDerivAt (fun t => xyEval p (q.1,t)) (xyEval (pderiv 1 p) q) q.2 := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa [xyEval] using (hasDerivAt_const q.2 r)
  | add p r hp hr => simpa only [xyEval, map_add] using! hp.fun_add hr
  | mul_X p i hp =>
    fin_cases i
    · simpa [xyEval, mul_comm] using! hp.fun_mul (hasDerivAt_const q.2 q.1)
    · simpa [xyEval, mul_comm, add_comm] using! hp.fun_mul (hasDerivAt_id q.2)
def regularWall (p : PlanePoly) : Set (ℝ × ℝ) := {q | xyEval p q = 0 ∧ xyEval (pderiv 1 p) q ≠ 0}
theorem localHomeo_regular (F : PlanePoly) : IsLocalHomeomorph (fun a : regularWall F => a.val.1) := by
  apply localHomeo_of_local_graph
  rintro q ⟨hf,hdy⟩
  let f := xyEval F
  have cd : ContDiffAt ℝ 1 f q := (contDiff_xy F).contDiffAt
  have hi : ((fderiv ℝ f q).comp (.inr ℝ ℝ ℝ)).IsInvertible := by
    have h₁ := (cd.hasStrictFDerivAt one_ne_zero).hasFDerivAt.comp q.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    have h₂ := (hasDerivAt_fiber F q).hasFDerivAt
    rw [h₁.unique h₂]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hdy), rfl⟩
  let g := cd.implicitFunction one_ne_zero hi
  have hg : Tendsto g (𝓝 q.1) (𝓝 q.2) :=
    (cd.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hi
  refine ⟨g,hg,?_,?_⟩
  · have hq : Tendsto (fun t => (t,g t)) (𝓝 q.1) (𝓝 q) := tendsto_id.prodMk_nhds hg
    have hn : ∀ᶠ v in 𝓝 q, xyEval (pderiv 1 F) v ≠ 0 :=
      ((contDiff_xy (pderiv 1 F)).continuous.continuousAt.eventually_ne hdy)
    filter_upwards [cd.eventually_apply_implicitFunction one_ne_zero hi, hq hn] with t ht htn
    exact ⟨ht.trans hf, htn⟩
  · filter_upwards [cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with v hv
    intro h
    exact hv.mp (h.1.trans hf.symm)
theorem fst_injOn_regular {p : PlanePoly} {S : Set (ℝ × ℝ)} (hs : IsPreconnected S)
    (hr : S ⊆ regularWall p) : S.InjOn Prod.fst := by
  intro a ha b hb h
  let a' : regularWall p := ⟨a,hr ha⟩
  have hb' := hs.subset_connectedComponentIn ha hr hb
  rw [connectedComponentIn_eq_image (hr ha)] at hb'
  obtain ⟨b',hc,he⟩ := hb'
  have hij := (sheet_component (localHomeo_regular p) a').injOn
  have hh : (a'.val).1 = (b'.val).1 := h.trans (congrArg Prod.fst he.symm)
  have h' : a' = b' := hij mem_connectedComponent hc hh
  exact (congrArg Subtype.val h').trans he
theorem abscissa_injOn_regular {p : PlanePoly} {S : Set (Fin 2 → ℝ)} (hs : IsPreconnected S)
    (hr : ∀ q ∈ S, eval q p = 0 ∧ eval q (pderiv 1 p) ≠ 0) : S.InjOn (fun q => q 0) := by
  let e : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ := Homeomorph.finTwoArrow
  have himage := hs.image e e.continuous.continuousOn
  have hsub : e '' S ⊆ regularWall p := by
    rintro _ ⟨q,hq,rfl⟩
    have hq' : ![(e q).1,(e q).2] = q := by ext i; fin_cases i <;> rfl
    simpa only [regularWall, mem_ofPred_eq, xyEval, hq'] using hr q hq
  intro a ha b hb heq
  apply e.injective
  exact fst_injOn_regular himage hsub (mem_image_of_mem e ha) (mem_image_of_mem e hb) heq
end Erdos104.TwinPlane
