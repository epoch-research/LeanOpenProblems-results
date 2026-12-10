import Submission.ShadowPaths

/-! Square deletion on a spanning graph and its exact cost in ordered edges. -/

namespace Shadow713.Support
open Finset SimpleGraph
noncomputable section

variable {V : Type*} {G H : SimpleGraph V}

theorem reverse3 {a i j b : V} (h : Path3 G a i j b) : Path3 G b j i a := by
  obtain ⟨e,f,g,h,i,j⟩ := h; exact ⟨g.symm,f.symm,e.symm,h.symm,j.symm,i.symm⟩

theorem reverse4 {a i z j b : V} (h : Path4 G a i z j b) : Path4 G b j z i a := by
  obtain ⟨e,f,g,k,d₁,d₂,d₃,d₄,d₅,d₆⟩ := h
  exact ⟨k.symm,g.symm,f.symm,e.symm,d₁.symm,d₆.symm,d₅.symm,d₄.symm,d₃.symm,d₂.symm⟩

def alternate (G : SimpleGraph V) (x y : V) : Prop := ∃ i j, Path3 G x i j y

theorem alternate_symm {x y : V} (h : alternate G x y) : alternate G y x := by
  obtain ⟨i,j,h⟩ := h; exact ⟨j,i,reverse3 h⟩

/-- Delete precisely the edges with a simple three-edge alternate. -/
def trim (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ alternate G x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,fun h' ↦ h.2 (alternate_symm h')⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

theorem trim_le : trim G ≤ G := fun _ _ h ↦ h.1

theorem trim_squareFree : SquareFree (trim G) := by
  intro a b hab x y ax bx ay by'; by_contra hxy
  exact ax.2 ⟨y,b,ay.1,by'.1.symm,bx.1,ax.1.ne,hab,Ne.symm hxy⟩

theorem free_sub (hG : J.Free G) (h : H ≤ G) : J.Free H := fun c ↦ hG (c.trans (IsContained.of_le h))

variable [Fintype V]

open Classical in
def nb (G : SimpleGraph V) (v : V) := univ.filter (G.Adj v)
@[simp] theorem mem_nb {x y : V} : y ∈ nb G x ↔ G.Adj x y := by simp [nb]
@[simp] theorem card_nb (v : V) : (nb G v).card = deg G v := rfl

theorem deg_sub (h : H ≤ G) (v : V) : deg H v ≤ deg G v :=
  card_le_card (s := nb H v) (t := nb G v) (fun _ h' ↦ mem_nb.mpr (h (mem_nb.mp h')))

open Classical in
/-- Ordered edges, so its cardinal is the **sum** of the degrees. -/
def darts (G : SimpleGraph V) := univ.filter fun e : V × V ↦ G.Adj e.1 e.2
@[simp] theorem mem_darts {e : V × V} : e ∈ darts G ↔ G.Adj e.1 e.2 := by simp [darts]

theorem card_darts : (darts G).card = ∑ v, deg G v := by
  simp only [darts,card_filter,Fintype.sum_prod_type,deg]

open Classical in
def sqDarts (G : SimpleGraph V) := (darts G).filter fun e ↦ alternate G e.1 e.2

theorem trim_cost : (∑ v, (deg G v : ℝ)) = (∑ v, (deg (trim G) v : ℝ)) + (sqDarts G).card := by
  classical
  have h : (darts G).filter (fun e ↦ ¬alternate G e.1 e.2) = darts (trim G) := by ext e; simp [trim]
  have he := (card_filter_add_card_filter_not (s := darts G) (fun e ↦ alternate G e.1 e.2))
  rw [h,card_darts,card_darts] at he
  exact_mod_cast (show (∑ v, deg G v) = (∑ v, deg (trim G) v) + (sqDarts G).card by dsimp [sqDarts]; omega)

end
end Shadow713.Support
