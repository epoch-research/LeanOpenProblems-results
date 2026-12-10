import Submission.LinkGraph
import Submission.HeavyPack

/-! Forward and reverse realizations of a link edge, with private interiors. -/
namespace T571.PairedLink
open Finset HeavyAux
variable {X : Type} {m : ℕ} {Q : Finset (Raw X m)} {G : SimpleGraph X} {u v : X}

noncomputable def occupied (Q : Finset (Raw X m)) (u v : X) : Finset X := by
  classical exact insert u (insert v (pool Q false ∪ pool Q true))

theorem point_mem (x : Vertex Q) : point x ∈ occupied Q u v := by
  classical
  obtain ⟨p,b,rfl⟩ := exists_node x
  apply mem_insert_of_mem; apply mem_insert_of_mem
  cases b
  · exact mem_union_left _ (node p false).2.property
  · exact mem_union_right _ (node p true).2.property

theorem anchor_mem (b : Bool) : anchor u v b ∈ occupied Q u v := by
  classical
  cases b <;> simp [anchor,occupied]

theorem point_ne_anchor (h : Rooted Q G u v) (x : Vertex Q) (b : Bool) :
    point x ≠ anchor u v b := by
  obtain ⟨p,a,rfl⟩ := exists_node x
  intro he
  have hij := congrArg Fin.val ((h _ p.property).1.1 (he.trans (anc_eq h p b).symm))
  cases a <;> cases b <;> simp [ancIdx,poleIdx] at hij

theorem mid_fresh (h : Rooted Q G u v) (hs : ByPosition Q) (p : Q) (i : Fin m) :
    p.val (midIdx i) ∉ occupied Q u v := by
  classical
  have noAnchor (b : Bool) : p.val (midIdx i) ≠ anchor u v b := by
    intro eq
    have hij := congrArg Fin.val ((h _ p.property).1.1 (eq.trans (anc_eq h p b).symm))
    cases b <;> simp [ancIdx,midIdx] at hij
    omega
  have noPole (b : Bool) : p.val (midIdx i) ∉ pool Q b := by
    rintro he
    obtain ⟨q,hq,eq⟩ := mem_image.mp he
    have hij := congrArg Fin.val (hs _ p.property _ hq _ _ eq.symm)
    cases b <;> simp [midIdx,poleIdx] at hij
    omega
  intro hx
  rcases mem_insert.mp hx with hu | hv
  · exact noAnchor false hu
  rcases mem_insert.mp hv with hv | hp
  · exact noAnchor true hv
  exact (mem_union.mp hp).elim (noPole false) (noPole true)

/-- Trim the two anchor edges. -/
def centerIdx (i : Fin (m+1+1)) : Fin (m+3+1) := ⟨i.val+1,by omega⟩
def center (p : Raw X m) : Seq X (m+1) := p ∘ centerIdx

theorem center_realizes (h : Rooted Q G u v) (hs : ByPosition Q) (p : Q) :
    Realizes G (occupied Q u v) (point (node p false)) (point (node p true)) (center p.val) := by
  have hp := (h _ p.property).1
  refine ⟨⟨hp.1.comp ?_,?_⟩,rfl,rfl,?_⟩
  · intro a b he
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))
  · intro i
    exact hp.2 ⟨i.val+1, by omega⟩
  · intro i hi hj
    let j : Fin m := ⟨i.val-1,by omega⟩
    have eq : centerIdx i = midIdx j := Fin.ext (by dsimp [centerIdx,midIdx,j]; omega)
    change p.val (centerIdx i) ∉ _
    rw [eq]
    exact mid_fresh h hs p j

/-- Role `true` as source traverses the central path backwards. -/
def track (p : Raw X m) : Bool → Seq X (m+1)
  | false => center p
  | true => center p ∘ Fin.rev

theorem track_realizes (h : Rooted Q G u v) (hs : ByPosition Q) (p : Q) (b : Bool) :
    Realizes G (occupied Q u v) (point (node p b)) (point (node p (!b))) (track p.val b) := by
  cases b
  · exact center_realizes h hs p
  · exact (center_realizes h hs p).reverse

theorem track_inside (p : Raw X m) (b : Bool) (i : Fin m) :
    ∃ j : Fin m, track p b (inside i) = p (midIdx j) := by
  cases b
  · exact ⟨i,rfl⟩
  · refine ⟨i.rev,congrArg p (Fin.ext ?_)⟩
    change (inside i).rev.val + 1 = i.rev.val + 2
    simp only [Fin.val_rev,inside]; omega

theorem same_path_of_hit (hs : ByPosition Q) (ht : Thinned Q) {p q : Q} {a b : Bool}
    {i j : Fin m} (he : track p.val a (inside i) = track q.val b (inside j)) : p = q := by
  obtain ⟨i',hi⟩ := track_inside p.val a i
  obtain ⟨j',hj⟩ := track_inside q.val b j
  have eq := hi.symm.trans (he.trans hj)
  have hij := congrArg Fin.val (hs _ p.property _ q.property _ _ eq)
  have ij : i' = j' := Fin.ext (Nat.add_right_cancel hij)
  subst j'
  exact Subtype.ext (ht _ p.property _ q.property (Or.inr ⟨_,eq⟩))

end T571.PairedLink
