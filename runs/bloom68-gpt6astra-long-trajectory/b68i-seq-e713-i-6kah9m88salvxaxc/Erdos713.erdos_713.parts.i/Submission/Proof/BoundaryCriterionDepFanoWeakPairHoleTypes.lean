import Submission.Proof.BoundaryCriterionDepFanoWeakPairFrames

/-! The seven real-cell failure types underlying the six audited hole charges.
They are predicates on the actual R18 filtered pencils. No selected ambiguous
meet is ever treated as unique. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open FanoExtraction LatinRepair
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev Grid := Σ F : Frame G, F.Row × F.Col
namespace Grid
variable {G}
abbrev F (x : Grid G) : Frame G := x.1
abbrev r (x : Grid G) : V := x.2.1.val
abbrev c (x : Grid G) : V := x.2.2.val
lemma row (x : Grid G) : x.F.Pencil x.F.u x.r := x.2.1.property
lemma col (x : Grid G) : x.F.Pencil x.F.v x.c := x.2.2.property
lemma r_ne_c (x : Grid G) : x.r ≠ x.c :=
  x.F.pencil_ne x.F.property.u_inc x.F.property.v_inc x.F.property.uv x.row x.col
lemma ext {x y : Grid G} (hF : x.F = y.F) (hr : x.r = y.r) (hc : x.c = y.c) : x = y := by
  rcases x with ⟨F,r,c⟩
  rcases y with ⟨H,r',c'⟩
  dsimp only [Grid.F,Grid.r,Grid.c] at hF hr hc
  subst H
  exact congrArg (Sigma.mk F) (Prod.ext (Subtype.ext hr) (Subtype.ext hc))

def Missing (x : Grid G) : Prop := ¬ ∃ s p, x.F.Cell x.r x.c s p
end Grid

abbrev Meet := {x : Grid G × V // G.Adj x.1.r x.2 ∧ G.Adj x.1.c x.2 ∧ UniqueCommon G x.1.r x.1.c}
namespace Meet
variable {G}
abbrev grid (x : Meet G) : Grid G := x.val.1
abbrev p (x : Meet G) : V := x.val.2
lemma pr (x : Meet G) : G.Adj x.grid.r x.p := x.property.1
lemma pc (x : Meet G) : G.Adj x.grid.c x.p := x.property.2.1
lemma rc (x : Meet G) : UniqueCommon G x.grid.r x.grid.c := x.property.2.2
lemma ext {x y : Meet G} (hg : x.grid = y.grid) (hp : x.p = y.p) : x = y :=
  Subtype.ext (Prod.ext hg hp)
lemma off_ell (x : Meet G) : ¬ G.Adj x.grid.F.ell x.p := by
  intro he
  have hu := x.grid.row.unique x.pr he x.grid.row.inc x.grid.F.property.u_inc
  have hv := x.grid.col.unique x.pc he x.grid.col.inc x.grid.F.property.v_inc
  exact x.grid.F.property.uv (hu.symm.trans hv)
lemma ne_u (x : Meet G) : x.p ≠ x.grid.F.u := by
  intro h; exact x.off_ell (h ▸ x.grid.F.property.u_inc)
lemma ne_v (x : Meet G) : x.p ≠ x.grid.F.v := by
  intro h; exact x.off_ell (h ▸ x.grid.F.property.v_inc)
lemma ne_w (x : Meet G) : x.p ≠ x.grid.F.w := by
  intro h; exact x.off_ell (h ▸ x.grid.F.property.w_inc)
end Meet

/-- A real row/column meet and an incident candidate symbol. It need not yet
pass the infinity-pencil or row/symbol/column/symbol uniqueness filters. -/
abbrev Join := {x : Meet G × V // G.Adj x.2 x.1.p ∧ G.Adj x.2 x.1.grid.F.w}
namespace Join
variable {G}
abbrev meet (x : Join G) : Meet G := x.val.1
abbrev grid (x : Join G) : Grid G := x.meet.grid
abbrev s (x : Join G) : V := x.val.2
lemma sp (x : Join G) : G.Adj x.s x.meet.p := x.property.1
lemma sw (x : Join G) : G.Adj x.s x.grid.F.w := x.property.2
lemma ne_ell (x : Join G) : x.s ≠ x.grid.F.ell := by
  intro h
  exact x.meet.off_ell (h ▸ x.sp)
lemma ext {x y : Join G} (hm : x.meet = y.meet) (hs : x.s = y.s) : x = y :=
  Subtype.ext (Prod.ext hm hs)
end Join

abbrev FilteredJoin := {x : Join G // x.grid.F.Pencil x.grid.F.w x.s}
namespace FilteredJoin
variable {G}
abbrev join (x : FilteredJoin G) : Join G := x.val
abbrev grid (x : FilteredJoin G) : Grid G := x.val.grid
abbrev meet (x : FilteredJoin G) : Meet G := x.val.meet
abbrev s (x : FilteredJoin G) : V := x.val.s
lemma sym (x : FilteredJoin G) : x.grid.F.Pencil x.grid.F.w x.s := x.property
lemma r_ne_s (x : FilteredJoin G) : x.grid.r ≠ x.s :=
  x.grid.F.pencil_ne x.grid.F.property.u_inc x.grid.F.property.w_inc
    x.grid.F.property.uw x.grid.row x.sym
lemma c_ne_s (x : FilteredJoin G) : x.grid.c ≠ x.s :=
  x.grid.F.pencil_ne x.grid.F.property.v_inc x.grid.F.property.w_inc
    x.grid.F.property.vw x.grid.col x.sym
end FilteredJoin

abbrev BadRC := {x : Grid G // codegree G x.r x.c ≠ 1}
abbrev BadPU := {x : Meet G // ¬ UniqueCommon G x.p x.grid.F.u}
abbrev BadPV := {x : Meet G // ¬ UniqueCommon G x.p x.grid.F.v}
abbrev BadPW := {x : Meet G // codegree G x.p x.grid.F.w ≠ 1}
abbrev BadSymbol := {x : Join G // ¬ UniqueCommon G x.s x.grid.F.ell}
abbrev BadRS := {x : FilteredJoin G // ¬ UniqueCommon G x.grid.r x.s}
abbrev BadCS := {x : FilteredJoin G // ¬ UniqueCommon G x.grid.c x.s}

abbrev Failure := BadRC G ⊕ BadPU G ⊕ BadPV G ⊕ BadPW G ⊕ BadSymbol G ⊕ BadRS G ⊕ BadCS G

def failureGrid : Failure G → Grid G
  | .inl x => x.val
  | .inr (.inl x) => x.val.grid
  | .inr (.inr (.inl x)) => x.val.grid
  | .inr (.inr (.inr (.inl x))) => x.val.grid
  | .inr (.inr (.inr (.inr (.inl x)))) => x.val.grid
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => x.val.grid
  | .inr (.inr (.inr (.inr (.inr (.inr x))))) => x.val.grid

/-- Exhaustive classification of every undefined real row-column cell. -/
theorem missing_has_failure (x : Grid G) (hx : x.Missing) : ∃ y : Failure G, failureGrid G y = x := by
  by_cases hrc : codegree G x.r x.c = 1
  · obtain ⟨⟨p,hpr,hpc⟩,hRC⟩ := (codegree_eq_one_iff G x.r x.c).mp hrc
    let z : Meet G := ⟨(x,p),hpr,hpc,hRC⟩
    by_cases hpu : UniqueCommon G p x.F.u
    · by_cases hpv : UniqueCommon G p x.F.v
      · by_cases hpw : codegree G p x.F.w = 1
        · obtain ⟨⟨s,hps,hws⟩,hPW⟩ := (codegree_eq_one_iff G p x.F.w).mp hpw
          let j : Join G := ⟨(z,s),hps.symm,hws.symm⟩
          by_cases hs : UniqueCommon G s x.F.ell
          · let sj : FilteredJoin G := ⟨j,⟨hws.symm,j.ne_ell,hs⟩⟩
            by_cases hrs : UniqueCommon G x.r s
            · by_cases hcs : UniqueCommon G x.c s
              · exact False.elim (hx ⟨s,p,x.row,x.col,sj.sym,hpr,hpc,hps.symm,hRC,hpu,hpv,hPW,hrs,hcs⟩)
              · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr ⟨sj,hcs⟩))))),rfl⟩
            · exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨sj,hrs⟩))))),rfl⟩
          · exact ⟨.inr (.inr (.inr (.inr (.inl ⟨j,hs⟩)))),rfl⟩
        · exact ⟨.inr (.inr (.inr (.inl ⟨z,hpw⟩))),rfl⟩
      · exact ⟨.inr (.inr (.inl ⟨z,hpv⟩)),rfl⟩
    · exact ⟨.inr (.inl ⟨z,hpu⟩),rfl⟩
  · exact ⟨.inl ⟨x,hrc⟩,rfl⟩

set_option synthInstance.maxSize 256

/-- A choice of failure is an injection because each failure retains the original
frame and ordered row-column pair. -/
theorem missing_card_le_failure : Fintype.card {x : Grid G // x.Missing} ≤ Fintype.card (Failure G) := by
  let f : {x : Grid G // x.Missing} → Failure G := fun x =>
    Classical.choose (missing_has_failure G x.val x.property)
  have h (x : {x : Grid G // x.Missing}) : failureGrid G (f x) = x.val :=
    Classical.choose_spec (missing_has_failure G x.val x.property)
  apply Fintype.card_le_of_injective f
  intro a b he
  exact Subtype.ext ((h a).symm.trans ((congrArg (failureGrid G) he).trans (h b)))

end BoundaryCriterionDepFanoWeakPair
