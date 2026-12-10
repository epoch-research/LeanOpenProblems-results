import Submission.E713.PPNRaw

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Color prescriptions are made only after packing and discarding heavy
pairs. The fourth row can use the same two witnesses as the packed triple. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PPN
open PFL (Triple)
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s L : ℕ} {B : Finset (Book V)}

namespace Raw
variable (i : Raw B L)
/-- Defined independently of the proofs that the book is valid and large. -/
def w := if h : ∃ u ∈ i.book.rows, u ∉ i.t.points then h.choose else i.t.x

lemma fourth (P : Packing G s B) (hs : 4 ≤ s) : i.w ∈ i.book.rows ∧ i.w ∉ i.t.points := by
  have h : ∃ u ∈ i.book.rows, u ∉ i.t.points := exists_mem_notMem_of_card_lt_card
    (i.t.card_points.trans_lt (by rw [(P.valid _ i.member).size]; omega))
  rw [w,dif_pos h]; exact h.choose_spec

lemma adj (P : Packing G s B) {u : V} (hu : u ∈ i.t.points) : G.Adj u i.book.left ∧ G.Adj u i.book.right :=
  (P.valid _ i.member).adj u (i.marks hu)

lemma fourth_adj (P : Packing G s B) (hs : 4 ≤ s) : G.Adj i.w i.book.left ∧ G.Adj i.w i.book.right :=
  (P.valid _ i.member).adj i.w (i.fourth P hs).1
end Raw

def prescribe (i : Raw B L) : Fin 8 → V :=
  ![i.t.x, i.t.y, i.t.z, i.w, i.book.left, i.book.right, i.book.left, i.book.right]

lemma consistent (P : Packing G s B) (hs : 4 ≤ s) (i : Raw B L) (j k : Fin 8)
    (he : prescribe i j = prescribe i k) : min j.val 4 = min k.val 4 := by
  let label (v : V) := if v = i.t.x then 0 else if v = i.t.y then 1 else
    if v = i.t.z then 2 else if v = i.w then 3 else (4:ℕ)
  have nw : i.w ≠ i.t.x ∧ i.w ≠ i.t.y ∧ i.w ≠ i.t.z := by
    simpa [Triple.points,not_or] using (i.fourth P hs).2
  have hx := i.adj P (u := i.t.x) (by simp [Triple.points])
  have hy := i.adj P (u := i.t.y) (by simp [Triple.points])
  have hz := i.adj P (u := i.t.z) (by simp [Triple.points])
  have hw := i.fourth_adj P hs
  have matchLabel (r : Fin 8) : label (prescribe i r) = min r.val 4 := by
    fin_cases r <;> simp [prescribe,label,i.wedge.ne.symm,i.xz_ne.symm,i.yz_ne.symm,
      nw.1,nw.2.1,nw.2.2,hx.1.ne',hx.2.ne',hy.1.ne',hy.2.ne',hz.1.ne',hz.2.ne',hw.1.ne',hw.2.ne']
  exact (matchLabel j).symm.trans ((congrArg label he).trans (matchLabel k))

abbrev Kept (B : Finset (Book V)) (L : ℕ) (c : V → Fin 5) := {i : Raw B L // MatchColor prescribe c i}

def witness (i : Raw B L) : Bool → V
  | false => i.book.left
  | true => i.book.right

def entries (P : Packing G s B) (hs : 4 ≤ s) (c : V → Fin 5) : Entries G (Kept B L c) where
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
  cp i _ e := by cases e; exacts [Fin.ext (i.property 4),Fin.ext (i.property 5)]
  pal_ne i _ := (P.valid _ i.val.member).ne
  ax i _ e := by
    have h := i.val.adj P (u := i.val.t.x) (by simp [Triple.points]); cases e; exacts [h.1,h.2]
  ay i _ e := by
    have h := i.val.adj P (u := i.val.t.y) (by simp [Triple.points]); cases e; exacts [h.1,h.2]
  az i e := by
    have h := i.val.adj P (u := i.val.t.z) (by simp [Triple.points]); cases e; exacts [h.1,h.2]
  aw i e := by cases e; exacts [(i.val.fourth_adj P hs).1,(i.val.fourth_adj P hs).2]

end Erdos713Partial.Prism.PPN
