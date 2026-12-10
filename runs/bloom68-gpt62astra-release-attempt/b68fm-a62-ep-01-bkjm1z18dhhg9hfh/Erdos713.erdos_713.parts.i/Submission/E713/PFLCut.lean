import Submission.E713.PFLRaw

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Eight color prescriptions: four different rows, then two copies of the
same ordered pair of witnesses. The alternate palette is used by `w`. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PFL
variable {V : Type} [Fintype V] {G : SimpleGraph V} {a : ℕ}

def prescribe (i : Raw G a) : Fin 8 → V :=
  ![i.t.x, i.t.y, i.t.z, i.w, i.q.1, i.q.2, i.q.1, i.q.2]

lemma consistent (i : Raw G a) (j k : Fin 8) (he : prescribe i j = prescribe i k) :
    min j.val 4 = min k.val 4 := by
  let label (v : V) := if v = i.t.x then 0 else if v = i.t.y then 1 else
    if v = i.t.z then 2 else if v = i.w then 3 else (4:ℕ)
  have nw : i.w ≠ i.t.x ∧ i.w ≠ i.t.y ∧ i.w ≠ i.t.z := by
    simpa [Triple.points,not_or] using i.fourth_out
  have hx := i.adj_of_point (r := i.t.x) (by simp [Triple.points])
  have hy := i.adj_of_point (r := i.t.y) (by simp [Triple.points])
  have hz := i.adj_of_point (r := i.t.z) (by simp [Triple.points])
  have hw := i.fourth_adj
  have matchLabel (r : Fin 8) : label (prescribe i r) = min r.val 4 := by
    fin_cases r <;> simp [prescribe,label,i.wedge.ne.symm,i.xz_ne.symm,i.yz_ne.symm,
      nw.1,nw.2.1,nw.2.2,hx.1.ne',hx.2.ne',hy.1.ne',hy.2.ne',hz.1.ne',hz.2.ne',hw.1.ne',hw.2.ne']
  exact (matchLabel j).symm.trans ((congrArg label he).trans (matchLabel k))

abbrev Kept (G : SimpleGraph V) (a : ℕ) (c : V → Fin 5) := {i : Raw G a // MatchColor prescribe c i}

def witness (i : Raw G a) : Bool → V
  | false => i.q.1
  | true => i.q.2

/-- The surviving entries satisfy both sets of adjacency constraints using the
owner itself, not an independently chosen alternate witness. -/
def entries (G : SimpleGraph V) (a : ℕ) (c : V → Fin 5) : Entries G (Kept G a c) where
  x i := i.val.t.x
  y i := i.val.t.y
  z i := i.val.t.z
  w i := i.val.w
  pal i _ := witness i.val
  color := c
  cx i := Fin.ext (i.property 0)
  cy i := Fin.ext (i.property 1)
  cz i := Fin.ext (i.property 2)
  cw i := Fin.ext (i.property 3)
  cp i _ e := by cases e
                 · exact Fin.ext (i.property 4)
                 · exact Fin.ext (i.property 5)
  pal_ne i _ := i.val.owner_ne
  ax i _ e := by
    have h := i.val.adj_of_point (r := i.val.t.x) (by simp [Triple.points]); cases e; exacts [h.1,h.2]
  ay i _ e := by
    have h := i.val.adj_of_point (r := i.val.t.y) (by simp [Triple.points]); cases e; exacts [h.1,h.2]
  az i e := by
    have h := i.val.adj_of_point (r := i.val.t.z) (by simp [Triple.points]); cases e; exacts [h.1,h.2]
  aw i e := by cases e; exacts [i.val.fourth_adj.1,i.val.fourth_adj.2]

end Erdos713Partial.Prism.PFL
