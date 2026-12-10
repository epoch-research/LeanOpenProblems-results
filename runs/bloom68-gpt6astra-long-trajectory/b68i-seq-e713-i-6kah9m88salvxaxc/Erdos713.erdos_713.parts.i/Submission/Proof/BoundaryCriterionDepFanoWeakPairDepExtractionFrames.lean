import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionPartialLatin
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionCounting

/-!
# Actual filtered pencils and weak-pair cells

All definitions are made directly in an ordinary simple graph. The two copies
of its vertices are represented by their roles as point and line labels; they
are NOT assumed to be disjoint in the ordinary graph.
-/
noncomputable section
namespace FanoExtraction
open LatinRepair
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} (G : SimpleGraph V)

structure FrameData (V : Type*) where
  ell : V
  u : V
  v : V
  w : V
  deriving Fintype, DecidableEq

structure GoodFrame (F : FrameData V) : Prop where
  uv : F.u ≠ F.v
  uw : F.u ≠ F.w
  vw : F.v ≠ F.w
  u_inc : G.Adj F.ell F.u
  v_inc : G.Adj F.ell F.v
  w_inc : G.Adj F.ell F.w
  uv_one : UniqueCommon G F.u F.v
  uw_one : UniqueCommon G F.u F.w
  vw_one : UniqueCommon G F.v F.w

abbrev Frame := {F : FrameData V // GoodFrame G F}

namespace Frame
variable {G} (F : Frame G)
abbrev ell : V := F.val.ell
abbrev u : V := F.val.u
abbrev v : V := F.val.v
abbrev w : V := F.val.w

/-- Filter out the infinity line and all multiple meetings with it. -/
structure Pencil (x r : V) : Prop where
  inc : G.Adj r x
  ne_ell : r ≠ F.ell
  unique : UniqueCommon G r F.ell

lemma pencil_ne {x y r s : V} (hx : G.Adj F.ell x) (hy : G.Adj F.ell y)
    (hne : x ≠ y) (hr : F.Pencil x r) (hs : F.Pencil y s) : r ≠ s := by
  intro hrs
  subst s
  exact hne (hr.unique hr.inc hx hs.inc hy)

/-- The filtered meet has cardinal exactly one, witnessed by its direction. -/
lemma Pencil.codegree_one {x r : V} (h : F.Pencil x r) (hx : G.Adj F.ell x) :
    CodegreeOne G r F.ell := ⟨⟨x,h.inc,hx⟩,h.unique⟩

lemma direction_codegrees : CodegreeOne G F.u F.v ∧ CodegreeOne G F.u F.w ∧
    CodegreeOne G F.v F.w :=
  ⟨⟨⟨F.ell,F.property.u_inc.symm,F.property.v_inc.symm⟩,F.property.uv_one⟩,
    ⟨⟨F.ell,F.property.u_inc.symm,F.property.w_inc.symm⟩,F.property.uw_one⟩,
    ⟨⟨F.ell,F.property.v_inc.symm,F.property.w_inc.symm⟩,F.property.vw_one⟩⟩

abbrev Row := {r // F.Pencil F.u r}
abbrev Col := {c // F.Pencil F.v c}
abbrev Sym := {s // F.Pencil F.w s}

/-- A defined cell and its actual meeting point. The ten local filters are
exactly the weak-pair construction; no chosen meets of ambiguous pairs occur. -/
structure Cell (r c s p : V) : Prop where
  row : F.Pencil F.u r
  col : F.Pencil F.v c
  sym : F.Pencil F.w s
  pr : G.Adj r p
  pc : G.Adj c p
  ps : G.Adj s p
  rc : UniqueCommon G r c
  pu : UniqueCommon G p F.u
  pv : UniqueCommon G p F.v
  pw : UniqueCommon G p F.w
  rs : UniqueCommon G r s
  cs : UniqueCommon G c s

namespace Cell
variable {F} {r c s p r' c' s' p' : V}

lemma off_ell (h : F.Cell r c s p) : ¬ G.Adj F.ell p := by
  intro he
  have hu : p = F.u := h.row.unique h.pr he h.row.inc F.property.u_inc
  have hv : p = F.v := h.col.unique h.pc he h.col.inc F.property.v_inc
  exact F.property.uv (hu.symm.trans hv)

lemma ne_u (h : F.Cell r c s p) : p ≠ F.u := by
  intro he; exact h.off_ell (he ▸ F.property.u_inc)
lemma ne_v (h : F.Cell r c s p) : p ≠ F.v := by
  intro he; exact h.off_ell (he ▸ F.property.v_inc)
lemma ne_w (h : F.Cell r c s p) : p ≠ F.w := by
  intro he; exact h.off_ell (he ▸ F.property.w_inc)

lemma point_unique (h : F.Cell r c s p) (h' : F.Cell r c s' p') : p = p' :=
  h.rc h.pr h.pc h'.pr h'.pc

lemma row_of_point_eq (h : F.Cell r c s p) (h' : F.Cell r' c' s' p')
    (hp : p = p') : r = r' := by
  subst p'
  exact h.pu h.pr.symm h.row.inc.symm h'.pr.symm h'.row.inc.symm

lemma col_of_point_eq (h : F.Cell r c s p) (h' : F.Cell r' c' s' p')
    (hp : p = p') : c = c' := by
  subst p'
  exact h.pv h.pc.symm h.col.inc.symm h'.pc.symm h'.col.inc.symm

lemma symbol_unique (h : F.Cell r c s p) (h' : F.Cell r c s' p') : s = s' := by
  have hp := h.point_unique h'
  subst p'
  exact h.pw h.ps.symm h.sym.inc.symm h'.ps.symm h'.sym.inc.symm

lemma row_injective (h : F.Cell r c s p) (h' : F.Cell r c' s p') : c = c' := by
  have hp : p = p' := h.rs h.pr h.ps h'.pr h'.ps
  exact h.col_of_point_eq h' hp

lemma col_injective (h : F.Cell r c s p) (h' : F.Cell r' c s p') : r = r' := by
  have hp : p = p' := h.cs h.pc h.ps h'.pc h'.ps
  exact h.row_of_point_eq h' hp

lemma row_col_codegree_one (h : F.Cell r c s p) : CodegreeOne G r c :=
  ⟨⟨p,h.pr,h.pc⟩,h.rc⟩
lemma row_symbol_codegree_one (h : F.Cell r c s p) : CodegreeOne G r s :=
  ⟨⟨p,h.pr,h.ps⟩,h.rs⟩
lemma col_symbol_codegree_one (h : F.Cell r c s p) : CodegreeOne G c s :=
  ⟨⟨p,h.pc,h.ps⟩,h.cs⟩
lemma point_u_codegree_one (h : F.Cell r c s p) : CodegreeOne G p F.u :=
  ⟨⟨r,h.pr.symm,h.row.inc.symm⟩,h.pu⟩
lemma point_v_codegree_one (h : F.Cell r c s p) : CodegreeOne G p F.v :=
  ⟨⟨c,h.pc.symm,h.col.inc.symm⟩,h.pv⟩
lemma point_w_codegree_one (h : F.Cell r c s p) : CodegreeOne G p F.w :=
  ⟨⟨s,h.ps.symm,h.sym.inc.symm⟩,h.pw⟩

end Cell

/-- An optional chart on the original vertex labels, useful before compression. -/
def table : OptionPartialLatin V V V :=
  ofRelation (fun r c s => ∃ p, F.Cell r c s p)
    (by rintro r c s t ⟨p,hp⟩ ⟨q,hq⟩; exact hp.symbol_unique hq)
    (by rintro r c d s ⟨p,hp⟩ ⟨q,hq⟩; exact hp.row_injective hq)
    (by rintro r t c s ⟨p,hp⟩ ⟨q,hq⟩; exact hp.col_injective hq)

lemma table_some (r c s : V) : F.table.cell r c = some s ↔ ∃ p, F.Cell r c s p :=
  ofRelation_some _ _ _ _ r c s

lemma table_none (r c : V) : F.table.cell r c = none ↔ ¬ ∃ s p, F.Cell r c s p :=
  ofRelation_none _ _ _ _ r c

/-- The actual pencil size, not an assumed chart dimension, is bounded by degree. -/
lemma pencil_card_le_degree [Fintype V] (x : V) :
    Fintype.card {r // F.Pencil x r} ≤ G.degree x := by
  let f : {r // F.Pencil x r} → G.neighborSet x := fun r => ⟨r.val,r.property.inc.symm⟩
  have hi : Function.Injective f := by
    intro r s h
    exact Subtype.ext (congrArg (fun z : G.neighborSet x => z.val) h)
  exact (Fintype.card_le_of_injective f hi).trans_eq (G.card_neighborSet_eq_degree x)

/-- Independent labels of the three pencils inside a common order. -/
structure Labeling (m : ℕ) where
  row : F.Row ↪ Fin m
  col : F.Col ↪ Fin m
  sym : F.Sym ↪ Fin m

/-- Padding is available from the ordinary maximum-degree bound alone. -/
def labelsOfDegree [Fintype V] {m : ℕ} (hd : ∀ x, G.degree x ≤ m) : F.Labeling m where
  row := embedFin F.Row ((F.pencil_card_le_degree F.u).trans (hd F.u))
  col := embedFin F.Col ((F.pencil_card_le_degree F.v).trans (hd F.v))
  sym := embedFin F.Sym ((F.pencil_card_le_degree F.w).trans (hd F.w))

end Frame
end FanoExtraction
