import Mathlib

/-!
# A global coordinate on a preconnected regular piece of a plane curve

An interval chart for a local homeomorphism `f : E → ℝ` is an open set on which
`f` is injective and whose image is an interval. Two such charts that meet
can be glued: their inverses agree on the entire intersection of the image
intervals by uniqueness of lifts. The union of interval charts through a
fixed point is therefore clopen, even when `f` itself is not a covering map.

For a plane polynomial `P`, the map `x ↦ (x (Fin.rev j), eval x P)` has
invertible differential wherever the `j`th partial does not vanish. Slicing
its inverse-function charts at level zero gives the local homeomorphism used
in `injOn_rev_of_eval_zero_pderiv_ne`.
-/

noncomputable section

open Set Filter Topology MvPolynomial

namespace ArcGraph104

section IntervalCharts

variable {E : Type*} [TopologicalSpace E] {f : E → ℝ}

private def IntervalChart (f : E → ℝ) (U : Set E) : Prop :=
  IsOpen U ∧ InjOn f U ∧ IsPreconnected (f '' U)

private theorem exists_intervalChart (hf : IsLocalHomeomorph f) (x : E) :
    ∃ U, IntervalChart f U ∧ x ∈ U := by
  obtain ⟨U, hU, hx, hi⟩ := hf.isLocallyInjective x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hf.isOpenMap U hU) (f x) (mem_image_of_mem f hx)
  refine ⟨U ∩ f ⁻¹' Metric.ball (f x) r, ⟨hU.inter (Metric.isOpen_ball.preimage hf.continuous),
    hi.mono inter_subset_left, ?_⟩, hx, Metric.mem_ball_self hr⟩
  rw [image_inter_preimage, inter_eq_self_of_subset_right hball]
  exact (convex_ball _ _).isPreconnected

private theorem IntervalChart.union [T2Space E] (hf : IsLocalHomeomorph f) {U V : Set E}
    (hU : IntervalChart f U) (hV : IntervalChart f V) {w : E} (hwU : w ∈ U) (hwV : w ∈ V) :
    IntervalChart f (U ∪ V) := by
  have : Nonempty E := ⟨w⟩
  let chart (s : Set E) (hs : IntervalChart f s) : OpenPartialHomeomorph E ℝ :=
    OpenPartialHomeomorph.ofContinuousOpen (hs.2.1.toPartialEquiv f s) hf.continuous.continuousOn
      hf.isOpenMap hs.1
  let e := chart U hU
  let d := chart V hV
  have hpre : IsPreconnected ((f '' U) ∩ (f '' V)) :=
    (hU.2.2.ordConnected.inter hV.2.2.ordConnected).isPreconnected
  have hsame : EqOn e.symm d.symm ((f '' U) ∩ (f '' V)) :=
    (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective hpre
      (e.continuousOn_symm.mono inter_subset_left) (d.continuousOn_symm.mono inter_subset_right)
      (fun _ hy => (e.right_inv hy.1).trans (d.right_inv hy.2).symm)
      ⟨mem_image_of_mem f hwU, mem_image_of_mem f hwV⟩
      ((e.left_inv hwU).trans (d.left_inv hwV).symm)
  have cross {x y : E} (hx : x ∈ U) (hy : y ∈ V) (hxy : f x = f y) : x = y := by
    calc
      x = e.symm (f x) := (e.left_inv hx).symm
      _ = d.symm (f x) := hsame ⟨mem_image_of_mem f hx, hxy ▸ mem_image_of_mem f hy⟩
      _ = d.symm (f y) := congrArg d.symm hxy
      _ = y := d.left_inv hy
  refine ⟨hU.1.union hV.1, ?_, ?_⟩
  · rintro x (hx | hx) y (hy | hy) hxy
    · exact hU.2.1 hx hy hxy
    · exact cross hx hy hxy
    · exact (cross hy hx hxy.symm).symm
    · exact hV.2.1 hx hy hxy
  · rw [image_union]
    exact IsPreconnected.union (f w) (mem_image_of_mem f hwU) (mem_image_of_mem f hwV) hU.2.2 hV.2.2

/-- A local homeomorphism from a Hausdorff space to the real line is injective
on any preconnected subset of its domain. No surjectivity or covering-map
hypothesis is needed. -/
theorem injOn_of_isLocalHomeomorph [T2Space E] (hf : IsLocalHomeomorph f)
    {S : Set E} (hS : IsPreconnected S) : InjOn f S := by
  intro a ha b hb hab
  let G : Set E := {y | ∃ U, IntervalChart f U ∧ a ∈ U ∧ y ∈ U}
  obtain ⟨U, hU, haU⟩ := exists_intervalChart hf a
  have haG : a ∈ G := ⟨U, hU, haU, haU⟩
  have ho : IsOpen G := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨V, hV, haV, hxV⟩
    exact ⟨V, fun y hy => ⟨V, hV, haV, hy⟩, hV.1, hxV⟩
  have hoc : IsOpen Gᶜ := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨V, hV, hxV⟩ := exists_intervalChart hf x
    refine ⟨V, ?_, hV.1, hxV⟩
    rintro y hyV ⟨W, hW, haW, hyW⟩
    exact hx ⟨W ∪ V, hW.union hf hV hyW hyV, Or.inl haW, Or.inr hxV⟩
  have hbG : b ∈ G := hS.subset_isClopen ⟨isOpen_compl_iff.mp hoc, ho⟩ ⟨a, ha, haG⟩ hb
  obtain ⟨V, hV, haV, hbV⟩ := hbG
  exact hV.2.1 haV hbV hab

end IntervalCharts

/-- Slice product-valued inverse-function charts at a fixed level. -/
private theorem isLocalHomeomorph_level {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : X → Z) (z : Z) {U : Set X} (hU : IsOpen U) (hf : Continuous f)
    (H : IsLocalHomeomorphOn (fun x => (f x, g x)) U) :
    IsLocalHomeomorph (fun x : {x : X // g x = z ∧ x ∈ U} => f x) := by
  let L := {x : X // g x = z ∧ x ∈ U}
  let q : L → Y := fun x => f x
  have hq : Continuous q := hf.comp continuous_subtype_val
  have hqo : IsOpenMap q := by
    intro A hA
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hA
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, hxe, he⟩ := H x x.property.2
    let W := e.source ∩ (V ∩ U)
    have hW : IsOpen (e '' W) := e.isOpen_image_of_subset_source
      (e.open_source.inter (hV.inter hU)) inter_subset_left
    refine ⟨(fun y => (y, z)) ⁻¹' (e '' W), ?_, hW.preimage (continuous_id.prodMk continuous_const), ?_⟩
    · rintro y ⟨w, hw, hwy⟩
      have hpair : (f w, g w) = (y, z) := (congrFun he w).trans hwy
      exact ⟨⟨w, congrArg Prod.snd hpair, hw.2.2⟩, hw.2.1, congrArg Prod.fst hpair⟩
    · refine ⟨x, ⟨hxe, hx, x.property.2⟩, ?_⟩
      exact (congrFun he x).symm.trans (Prod.ext rfl x.property.1)
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨e, hxe, he⟩ := H x x.property.2
  let D : Set L := Subtype.val ⁻¹' e.source
  have hD : IsOpen D := e.open_source.preimage continuous_subtype_val
  refine ⟨D, hD.mem_nhds hxe, .of_continuous_injective_isOpenMap
    (hq.comp continuous_subtype_val) ?_ (hqo.domRestrict hD)⟩
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply e.injOn a.property b.property
  exact (congrFun he a.val.val).symm.trans <|
    (Prod.ext hab (a.val.property.1.trans b.val.property.1.symm)).trans (congrFun he b.val.val)

abbrev Point := Fin 2 → ℝ
abbrev Poly := MvPolynomial (Fin 2) ℝ

/-- Strict differentiability of polynomial evaluation, with the two formal
partials giving the coefficients of its differential. -/
private theorem exists_eval_deriv (P : Poly) (x : Point) :
    ∃ L : Point →L[ℝ] ℝ, HasStrictFDerivAt (fun y => eval y P) L x ∧
      ∀ v, L v = eval x (pderiv 0 P) * v 0 + eval x (pderiv 1 P) * v 1 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, by simp⟩
    simpa only [eval_C] using (hasStrictFDerivAt_const (𝕜 := ℝ) c x)
  | add p q hp hq =>
    obtain ⟨L, hL, hLp⟩ := hp
    obtain ⟨M, hM, hMq⟩ := hq
    refine ⟨L + M, ?_, fun v => ?_⟩
    · simpa only [map_add] using hL.fun_add hM
    · simp only [add_apply, hLp, hMq, map_add]
      ring
  | mul_X p i hp =>
    obtain ⟨L, hL, hLp⟩ := hp
    have h := hL.fun_mul (hasStrictFDerivAt_apply (𝕜 := ℝ) i x)
    refine ⟨eval x p • ContinuousLinearMap.proj i + x i • L, ?_, fun v => ?_⟩
    · simpa only [map_mul, eval_X] using h
    · fin_cases i <;> simp [hLp, pderiv_X] <;> ring

/-- The inverse function theorem for the map `(other coordinate, P)`. -/
theorem isLocalHomeomorphOn_coord_eval (P : Poly) (j : Fin 2) :
    IsLocalHomeomorphOn (fun x : Point => (x j.rev, eval x P))
      {x | eval x (pderiv j P) ≠ 0} := by
  intro x hx
  obtain ⟨L, hd, hL⟩ := exists_eval_deriv P x
  let A : Point →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.proj j.rev).prod L
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    have hv₁ : v j.rev = 0 := congrArg Prod.fst hv
    have hv₂ : L v = 0 := congrArg Prod.snd hv
    rw [hL] at hv₂
    fin_cases j
    · change v 1 = 0 at hv₁
      have hm : eval x (pderiv 0 P) * v 0 = 0 := by simpa only [hv₁, mul_zero, add_zero] using hv₂
      have hv₀ := (mul_eq_zero.mp hm).resolve_left hx
      funext i; fin_cases i <;> assumption
    · change v 0 = 0 at hv₁
      have hm : eval x (pderiv 1 P) * v 1 = 0 := by simpa only [hv₁, mul_zero, zero_add] using hv₂
      have hv₀ := (mul_eq_zero.mp hm).resolve_left hx
      funext i; fin_cases i <;> assumption
  have hdim : Module.finrank ℝ Point = Module.finrank ℝ (ℝ × ℝ) := by
    simp [Point, Module.finrank_prod]
  let e := (A.toLinearMap.linearEquivOfInjective hi hdim).toContinuousLinearEquiv
  have he : (e : Point →L[ℝ] ℝ × ℝ) = A := by ext v <;> rfl
  have hA : HasStrictFDerivAt (fun y : Point => (y j.rev, eval y P)) (e : Point →L[ℝ] ℝ × ℝ) x := by
    rw [he]
    exact (hasStrictFDerivAt_apply (𝕜 := ℝ) j.rev x).prodMk hd
  exact ⟨hA.toOpenPartialHomeomorph _, hA.mem_toOpenPartialHomeomorph_source, rfl⟩

/-- The portion of the zero locus at which the `j`th formal partial does not vanish. -/
def regularLocus (P : Poly) (j : Fin 2) : Set Point :=
  {x | eval x P = 0 ∧ eval x (pderiv j P) ≠ 0}

/-- The complementary coordinate is a local homeomorphism on the regular locus. -/
theorem isLocalHomeomorph_coord_regularLocus (P : Poly) (j : Fin 2) :
    IsLocalHomeomorph (fun x : regularLocus P j => x.val j.rev) :=
  isLocalHomeomorph_level (fun x : Point => x j.rev) (fun x => eval x P) 0
    (isOpen_ne_fun (pderiv j P).continuous_eval continuous_const) (continuous_apply _)
    (isLocalHomeomorphOn_coord_eval P j)

/-- On any preconnected subset of the zero set of a real plane polynomial,
nonvanishing of one fixed ordinary partial derivative makes the other
coordinate globally injective. -/
theorem injOn_rev_of_eval_zero_pderiv_ne (P : Poly) (j : Fin 2) {S : Set Point}
    (hP : ∀ x ∈ S, eval x P = 0) (hD : ∀ x ∈ S, eval x (pderiv j P) ≠ 0)
    (hS : IsPreconnected S) : InjOn (fun x : Point => x (Fin.rev j)) S := by
  have hsub : S ⊆ regularLocus P j := fun x hx => ⟨hP x hx, hD x hx⟩
  let T : Set (regularLocus P j) := Subtype.val ⁻¹' S
  have hT : IsPreconnected T := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rwa [image_preimage_eq_of_subset (hsub.trans Subtype.range_coe.superset)]
  have hi := injOn_of_isLocalHomeomorph (isLocalHomeomorph_coord_regularLocus P j) hT
  intro x hx y hy he
  exact congrArg Subtype.val (hi (x₁ := ⟨x, hsub hx⟩) hx (x₂ := ⟨y, hsub hy⟩) hy he)

end ArcGraph104
