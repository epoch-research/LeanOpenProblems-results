import Submission.E713.PRVRail

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Between rails we hold the word and the entire first list fixed. At any
specified position the second mover is a permutation of its own start. -/
noncomputable section
open scoped Classical
namespace Erdos713Partial.Prism.PRV

abbrev Draw (X : Type) := Word 63 X × X
abbrev Two (X : Type) := Draw X × X

def swapStarts (X : Type) : Two X ≃ Two X where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {hs : Hosts} (h : Covered hs) (ht : Thin hs)

include ht in
lemma success_other : UA (fun i (p : Two (V hs i)) ↦ Success (h.closed i) p.1.1 p.2) :=
  ((success_full h ht).prod_fst (Y := V hs)).comp_equiv fun _ ↦ swapStarts _

private lemma cross_point (F : ∀ i, Draw (V hs i) → V hs i) (j : Ix) :
    UA (fun i (p : Two (V hs i)) ↦ F i p.1 ≠ moves (h.t i) p.1.1 p.2 j) := by
  apply (miss (hs := hs) (K := fun _ ↦ 1) (by simpa using atom_small hs)
    (fun i q x ↦ x = F i q) (fun _ _ ↦ (num_eq_pt _).le)
    (fun i q ↦ path (h.t i) q.1 j)).mono
  intro _ _ hn; exact Ne.symm hn

include ht

private lemma cross_wit (F : ∀ i, Draw (V hs i) → V hs i) (j : Ix) (b : Bool) :
    UA (fun i (p : Two (V hs i)) ↦ F i p.1 ≠ wit (h.closed i) (moves (h.t i) p.1.1 p.2) j b) := by
  have ha := miss (small_degree hs ht) (fun i q x ↦ (hs.G i).Adj (F i q) x)
    (fun i _ ↦ num_adj hs i _) (fun i q ↦ path (h.t i) q.1 j)
  apply (ha.and (success_other h ht)).mono
  rintro i p ⟨hn,hsuc⟩ eq; apply hn; rw [eq]; exact (pal_adj (h.closed i) (hsuc.edge j) b).1.symm

lemma across_full : UA (fun i (p : Two (V hs i)) ↦ Across (h.closed i)
    (moves (h.t i) p.1.1 p.1.2) (moves (h.t i) p.1.1 p.2)) := by
  let pt i (q : Draw (V hs i)) := point (h.t i) (moves (h.t i) q.1 q.2)
  let col i (q : Draw (V hs i)) := wit (h.closed i) (moves (h.t i) q.1 q.2)
  have pm := full_all fun r ↦ full_all fun j ↦ cross_point h (fun i q ↦ pt i q r) j
  have rc := full_all fun r ↦ full_all fun j ↦ full_all fun b ↦ cross_wit h ht (fun i q ↦ pt i q r) j b
  have cc := full_all fun k ↦ full_all fun a ↦ full_all fun j ↦ full_all fun b ↦
    cross_wit h ht (fun i q ↦ col i q k a) j b
  exact ((pm.and rc).and cc).mono fun _ _ ⟨⟨u,v⟩,w⟩ ↦ ⟨u,v,w⟩

end Erdos713Partial.Prism.PRV
