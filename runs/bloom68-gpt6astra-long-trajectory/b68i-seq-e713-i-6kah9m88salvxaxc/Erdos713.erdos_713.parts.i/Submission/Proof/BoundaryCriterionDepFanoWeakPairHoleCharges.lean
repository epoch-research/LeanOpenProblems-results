import Submission.Proof.BoundaryCriterionDepFanoWeakPairHoleTypes

/-! The six real-cell charges (the two point-direction and two line-symbol
charges are written separately). Every charge is an actual finite injection;
ordinary vertices may coincide across the point/line roles. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open FanoExtraction
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256
set_option maxHeartbeats 0

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

lemma multiple_of_not_unique {x y : V} (h : ¬ UniqueCommon G x y) : 2 ≤ codegree G x y := by
  rw [uniqueCommon_iff] at h
  omega

lemma pencil_direction_eq {F H : Frame G} {x y r s : V}
    (hx : F.Pencil x r) (hy : H.Pencil y s)
    (hi : G.Adj F.ell x) (hj : G.Adj H.ell y)
    (he : F.ell = H.ell) (hr : r = s) : x = y := by
  apply hx.unique hx.inc hi
  · rw [hr]; exact hy.inc
  · rw [he]; exact hj

lemma grid_u_eq {x y : Grid G} (he : x.F.ell = y.F.ell) (hr : x.r = y.r) : x.F.u = y.F.u :=
  pencil_direction_eq G x.row y.row x.F.property.u_inc y.F.property.u_inc he hr
lemma grid_v_eq {x y : Grid G} (he : x.F.ell = y.F.ell) (hc : x.c = y.c) : x.F.v = y.F.v :=
  pencil_direction_eq G x.col y.col x.F.property.v_inc y.F.property.v_inc he hc
lemma symbol_w_eq {x y : FilteredJoin G} (he : x.grid.F.ell = y.grid.F.ell)
    (hs : x.s = y.s) : x.grid.F.w = y.grid.F.w :=
  pencil_direction_eq G x.sym y.sym x.grid.F.property.w_inc y.grid.F.property.w_inc he hs
lemma frame_ell_eq {F H : Frame G} (hu : F.u = H.u) (hv : F.v = H.v) : F.ell = H.ell := by
  apply F.property.uv_one F.property.u_inc.symm F.property.v_inc.symm
  · change G.Adj F.u H.ell
    rw [hu]; exact H.property.u_inc.symm
  · change G.Adj F.v H.ell
    rw [hv]; exact H.property.v_inc.symm

lemma grid_ext' {x y : Grid G} (he : x.F.ell = y.F.ell) (hu : x.F.u = y.F.u)
    (hv : x.F.v = y.F.v) (hw : x.F.w = y.F.w) (hr : x.r = y.r) (hc : x.c = y.c) : x = y :=
  Grid.ext (Subtype.ext (frameData_ext he hu hv hw)) hr hc

private lemma exceptional_three {A : Type*} [Fintype A] {D : ℕ}
    (f : A → ExceptionalPair G × (Fin D × Fin D × Fin D)) (hi : Function.Injective f) :
    Fintype.card A ≤ (U G+M G)*D^3 := by
  have h := Fintype.card_le_of_injective f hi
  have hc := exceptionalPair_card_le G
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  have hm := Nat.mul_le_mul_right (D*(D*D)) hc
  simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using h.trans hm

private lemma multiple_three {A : Type*} [Fintype A] {D : ℕ}
    (f : A → MultipleWitness G × (Fin D × Fin D × Fin D)) (hi : Function.Injective f) :
    Fintype.card A ≤ Z G*D^3 := by
  have h := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_prod,Fintype.card_fin,multipleWitness_card,pow_succ,
    pow_zero,mul_one,one_mul,mul_assoc] using h

private lemma multiple_vertex_neighbor {A : Type*} [Fintype A] {D : ℕ}
    (f : A → MultipleWitness G × (V × Fin D)) (hi : Function.Injective f) :
    Fintype.card A ≤ Fintype.card V*D*Z G := by
  have h := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_prod,Fintype.card_fin,multipleWitness_card,mul_comm,mul_left_comm,
    mul_assoc] using h

/-- The ordered row-column exceptional pair has three genuine neighbor choices.
The good-frame unique join recovers the infinity line. -/
theorem badRC_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card (BadRC G) ≤ (U G+M G)*D^3 := by
  let enc : BadRC G → ExceptionalPair G × (Fin D × Fin D × Fin D) := fun x =>
    (⟨⟨(x.val.r,x.val.c),x.val.r_ne_c⟩,x.property⟩,
      neighborLabels G hd x.val.r ⟨x.val.F.u,x.val.row.inc⟩,
      neighborLabels G hd x.val.c ⟨x.val.F.v,x.val.col.inc⟩,
      neighborLabels G hd x.val.F.ell ⟨x.val.F.w,x.val.F.property.w_inc⟩)
  apply exceptional_three G enc
  intro a b h
  have hr := congrArg (fun z : ExceptionalPair G × (Fin D × Fin D × Fin D) => z.1.val.val.1) h
  have hc := congrArg (fun z : ExceptionalPair G × (Fin D × Fin D × Fin D) => z.1.val.val.2) h
  have hu := neighborLabels_inj G hd hr a.val.row.inc b.val.row.inc
    (congrArg (fun z => z.2.1) h)
  have hv := neighborLabels_inj G hd hc a.val.col.inc b.val.col.inc
    (congrArg (fun z => z.2.2.1) h)
  have he := frame_ell_eq G hu hv
  have hw := neighborLabels_inj G hd he a.val.F.property.w_inc b.val.F.property.w_inc
    (congrArg (fun z => z.2.2.2) h)
  exact Subtype.ext (grid_ext' G he hu hv hw hr hc)

/-- Multiple p-u joins are charged by their full codegree: the row is a chosen
common neighbor. The filtered column recovers v. -/
theorem badPU_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card (BadPU G) ≤ Z G*D^3 := by
  let enc : BadPU G → MultipleWitness G × (Fin D × Fin D × Fin D) := fun x =>
    (⟨⟨⟨(x.val.grid.F.u,x.val.p),x.val.ne_u.symm⟩,
        multiple_of_not_unique G (fun h => x.property h.symm)⟩,
       x.val.grid.r,x.val.grid.row.inc.symm,x.val.pr.symm⟩,
      neighborLabels G hd x.val.grid.F.u ⟨x.val.grid.F.ell,x.val.grid.F.property.u_inc.symm⟩,
      neighborLabels G hd x.val.p ⟨x.val.grid.c,x.val.pc.symm⟩,
      neighborLabels G hd x.val.grid.F.ell ⟨x.val.grid.F.w,x.val.grid.F.property.w_inc⟩)
  apply multiple_three G enc
  intro a b h
  have hu := congrArg (fun z : MultipleWitness G × (Fin D × Fin D × Fin D) => z.1.1.val.val.1) h
  have hp := congrArg (fun z : MultipleWitness G × (Fin D × Fin D × Fin D) => z.1.1.val.val.2) h
  have hr := congrArg (fun z : MultipleWitness G × (Fin D × Fin D × Fin D) => z.1.2.val) h
  have he := neighborLabels_inj G hd hu a.val.grid.F.property.u_inc.symm b.val.grid.F.property.u_inc.symm
    (congrArg (fun z => z.2.1) h)
  have hc := neighborLabels_inj G hd hp a.val.pc.symm b.val.pc.symm (congrArg (fun z => z.2.2.1) h)
  have hw := neighborLabels_inj G hd he a.val.grid.F.property.w_inc b.val.grid.F.property.w_inc
    (congrArg (fun z => z.2.2.2) h)
  have hv := grid_v_eq G he hc
  exact Subtype.ext (Meet.ext (grid_ext' G he hu hv hw hr hc) hp)

theorem badPV_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card (BadPV G) ≤ Z G*D^3 := by
  let enc : BadPV G → MultipleWitness G × (Fin D × Fin D × Fin D) := fun x =>
    (⟨⟨⟨(x.val.grid.F.v,x.val.p),x.val.ne_v.symm⟩,
        multiple_of_not_unique G (fun h => x.property h.symm)⟩,
       x.val.grid.c,x.val.grid.col.inc.symm,x.val.pc.symm⟩,
      neighborLabels G hd x.val.grid.F.v ⟨x.val.grid.F.ell,x.val.grid.F.property.v_inc.symm⟩,
      neighborLabels G hd x.val.p ⟨x.val.grid.r,x.val.pr.symm⟩,
      neighborLabels G hd x.val.grid.F.ell ⟨x.val.grid.F.w,x.val.grid.F.property.w_inc⟩)
  apply multiple_three G enc
  intro a b h
  have hv := congrArg (fun z : MultipleWitness G × (Fin D × Fin D × Fin D) => z.1.1.val.val.1) h
  have hp := congrArg (fun z : MultipleWitness G × (Fin D × Fin D × Fin D) => z.1.1.val.val.2) h
  have hc := congrArg (fun z : MultipleWitness G × (Fin D × Fin D × Fin D) => z.1.2.val) h
  have he := neighborLabels_inj G hd hv a.val.grid.F.property.v_inc.symm b.val.grid.F.property.v_inc.symm
    (congrArg (fun z => z.2.1) h)
  have hr := neighborLabels_inj G hd hp a.val.pr.symm b.val.pr.symm (congrArg (fun z => z.2.2.1) h)
  have hw := neighborLabels_inj G hd he a.val.grid.F.property.w_inc b.val.grid.F.property.w_inc
    (congrArg (fun z => z.2.2.2) h)
  have hu := grid_u_eq G he hr
  exact Subtype.ext (Meet.ext (grid_ext' G he hu hv hw hr hc) hp)

/-- The exceptional point-symbol-direction pair is ordered and distinct; both
other directions are recovered from filtered infinity meets. -/
theorem badPW_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card (BadPW G) ≤ (U G+M G)*D^3 := by
  let enc : BadPW G → ExceptionalPair G × (Fin D × Fin D × Fin D) := fun x =>
    (⟨⟨(x.val.p,x.val.grid.F.w),x.val.ne_w⟩,x.property⟩,
      neighborLabels G hd x.val.grid.F.w ⟨x.val.grid.F.ell,x.val.grid.F.property.w_inc.symm⟩,
      neighborLabels G hd x.val.p ⟨x.val.grid.r,x.val.pr.symm⟩,
      neighborLabels G hd x.val.p ⟨x.val.grid.c,x.val.pc.symm⟩)
  apply exceptional_three G enc
  intro a b h
  have hp := congrArg (fun z : ExceptionalPair G × (Fin D × Fin D × Fin D) => z.1.val.val.1) h
  have hw := congrArg (fun z : ExceptionalPair G × (Fin D × Fin D × Fin D) => z.1.val.val.2) h
  have he := neighborLabels_inj G hd hw a.val.grid.F.property.w_inc.symm b.val.grid.F.property.w_inc.symm
    (congrArg (fun z => z.2.1) h)
  have hr := neighborLabels_inj G hd hp a.val.pr.symm b.val.pr.symm (congrArg (fun z => z.2.2.1) h)
  have hc := neighborLabels_inj G hd hp a.val.pc.symm b.val.pc.symm (congrArg (fun z => z.2.2.2) h)
  exact Subtype.ext (Meet.ext (grid_ext' G he (grid_u_eq G he hr) (grid_v_eq G he hc) hw hr hc) hp)

/-- The rejected symbol-infinity pair has its common neighbor w already chosen;
the corresponding weight is Z. -/
theorem badSymbol_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card (BadSymbol G) ≤ Z G*D^3 := by
  let enc : BadSymbol G → MultipleWitness G × (Fin D × Fin D × Fin D) := fun x =>
    (⟨⟨⟨(x.val.s,x.val.grid.F.ell),x.val.ne_ell⟩,multiple_of_not_unique G x.property⟩,
       x.val.grid.F.w,x.val.sw,x.val.grid.F.property.w_inc⟩,
      neighborLabels G hd x.val.s ⟨x.val.meet.p,x.val.sp⟩,
      neighborLabels G hd x.val.meet.p ⟨x.val.grid.r,x.val.meet.pr.symm⟩,
      neighborLabels G hd x.val.meet.p ⟨x.val.grid.c,x.val.meet.pc.symm⟩)
  apply multiple_three G enc
  intro a b h
  have hs := congrArg (fun z : MultipleWitness G × (Fin D × Fin D × Fin D) => z.1.1.val.val.1) h
  have he := congrArg (fun z : MultipleWitness G × (Fin D × Fin D × Fin D) => z.1.1.val.val.2) h
  have hw := congrArg (fun z : MultipleWitness G × (Fin D × Fin D × Fin D) => z.1.2.val) h
  have hp := neighborLabels_inj G hd hs a.val.sp b.val.sp (congrArg (fun z => z.2.1) h)
  have hr := neighborLabels_inj G hd hp a.val.meet.pr.symm b.val.meet.pr.symm (congrArg (fun z => z.2.2.1) h)
  have hc := neighborLabels_inj G hd hp a.val.meet.pc.symm b.val.meet.pc.symm (congrArg (fun z => z.2.2.2) h)
  exact Subtype.ext (Join.ext (Meet.ext (grid_ext' G he (grid_u_eq G he hr)
    (grid_v_eq G he hc) hw hr hc) hp) hs)

/-- The final row-symbol collision exposes ell freely and c as a true neighbor
of p. All three directions are recovered by already-required filtered meets. -/
theorem badRS_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card (BadRS G) ≤ Fintype.card V*D*Z G := by
  let enc : BadRS G → MultipleWitness G × (V × Fin D) := fun x =>
    (⟨⟨⟨(x.val.grid.r,x.val.s),x.val.r_ne_s⟩,multiple_of_not_unique G x.property⟩,
       x.val.meet.p,x.val.meet.pr,x.val.join.sp⟩,
      x.val.grid.F.ell,neighborLabels G hd x.val.meet.p ⟨x.val.grid.c,x.val.meet.pc.symm⟩)
  apply multiple_vertex_neighbor G enc
  intro a b h
  have hr := congrArg (fun z : MultipleWitness G × (V × Fin D) => z.1.1.val.val.1) h
  have hs := congrArg (fun z : MultipleWitness G × (V × Fin D) => z.1.1.val.val.2) h
  have hp := congrArg (fun z : MultipleWitness G × (V × Fin D) => z.1.2.val) h
  have he := congrArg (fun z => z.2.1) h
  have hc := neighborLabels_inj G hd hp a.val.meet.pc.symm b.val.meet.pc.symm (congrArg (fun z => z.2.2) h)
  have hg := grid_ext' G he (grid_u_eq G he hr) (grid_v_eq G he hc) (symbol_w_eq G he hs) hr hc
  exact Subtype.ext (Subtype.ext (Join.ext (Meet.ext hg hp) hs))

theorem badCS_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card (BadCS G) ≤ Fintype.card V*D*Z G := by
  let enc : BadCS G → MultipleWitness G × (V × Fin D) := fun x =>
    (⟨⟨⟨(x.val.grid.c,x.val.s),x.val.c_ne_s⟩,multiple_of_not_unique G x.property⟩,
       x.val.meet.p,x.val.meet.pc,x.val.join.sp⟩,
      x.val.grid.F.ell,neighborLabels G hd x.val.meet.p ⟨x.val.grid.r,x.val.meet.pr.symm⟩)
  apply multiple_vertex_neighbor G enc
  intro a b h
  have hc := congrArg (fun z : MultipleWitness G × (V × Fin D) => z.1.1.val.val.1) h
  have hs := congrArg (fun z : MultipleWitness G × (V × Fin D) => z.1.1.val.val.2) h
  have hp := congrArg (fun z : MultipleWitness G × (V × Fin D) => z.1.2.val) h
  have he := congrArg (fun z => z.2.1) h
  have hr := neighborLabels_inj G hd hp a.val.meet.pr.symm b.val.meet.pr.symm (congrArg (fun z => z.2.2) h)
  have hg := grid_ext' G he (grid_u_eq G he hr) (grid_v_eq G he hc) (symbol_w_eq G he hs) hr hc
  exact Subtype.ext (Subtype.ext (Join.ext (Meet.ext hg hp) hs))

/-- Total actual failed real cells, with no padding contribution. -/
theorem real_holes_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) :
    Fintype.card {x : Grid G // x.Missing} ≤
      2*(U G+M G)*D^3 + 3*Z G*D^3 + 2*Fintype.card V*D*Z G := by
  have h := missing_card_le_failure G
  simp only [Failure,Fintype.card_sum] at h
  have h₁ := badRC_bound G hd
  have h₂ := badPU_bound G hd
  have h₃ := badPV_bound G hd
  have h₄ := badPW_bound G hd
  have h₅ := badSymbol_bound G hd
  have h₆ := badRS_bound G hd
  have h₇ := badCS_bound G hd
  nlinarith

end BoundaryCriterionDepFanoWeakPair
