import Submission.BESepPaths
import Submission.BESepComponents
import Submission.EGBagPeel

/-! # A bounded separator in a graph without long cycles

Follow a component of size greater than `2*k` after deleting each entry vertex,
maintaining a path back to the root.  When no large child is left, group children
to get `k ≤ |A| ≤ 2*k`. Besides the entry, its external neighbors can lie only
among the most recent `k` ancestors. -/

namespace Erdos184.BackupExtraction
open EG Finset
variable {V : Type*}

namespace Sep

private def Exposed (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ A X : Finset V, A ⊆ S ∧ A.Nonempty ∧ A.card ≤ 2*k ∧ A ⊆ X ∧ X ⊆ S ∧
    (∀ u ∈ A, ∀ v, G.Adj u v → v ∈ X) ∧ X.card ≤ 4*k ∧ X.card ≤ 3*A.card

/-- Descend only when there is a large child.  All edges leaving the active
component go back to the stack; in particular they do not go to other branches. -/
private theorem descend {G : SimpleGraph V} {E : Edges V} {S : Finset V} {k : ℕ}
    (he : ∀ {a b}, G.Adj a b → s(a,b) ∈ E) (hk : 2 ≤ k) (hshort : Short E k)
    (C : Finset V) (x : V) (stack : List V) (hbig : 2*k < C.card) (hx : x ∈ C)
    (hc : Conn G C) (hCS : C ⊆ S) (hstackS : ∀ v ∈ stack, v ∈ S)
    (hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v ∈ stack)
    (hdis : ∀ u ∈ C, u ∉ stack) (hnd : stack.Nodup) (hpath : (x :: stack).IsChain G.Adj) :
    Exposed G S k := by
  classical
  let D := C.erase x
  have hDC : D ⊆ C := erase_subset _ _
  by_cases hlarge : ∃ z ∈ D, 2*k < (comp G D z).card
  · obtain ⟨z,hz,hsize⟩ := hlarge
    obtain ⟨y,hy,hxy⟩ := child_entry hc hx hz
    have hsub : comp G D z ⊆ D := comp_sub
    have hlt : (comp G D z).card < C.card := (card_le_card hsub).trans_lt (card_erase_lt_of_mem hx)
    refine descend he hk hshort (comp G D z) y (x :: stack) hsize hy comp_conn
      (hsub.trans (hDC.trans hCS)) ?_ ?_ ?_ (List.nodup_cons.mpr ⟨hdis x hx,hnd⟩)
      (List.isChain_cons_cons.mpr ⟨hxy.symm,hpath⟩)
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hCS hx
      · exact hstackS v hv
    · intro u hu v huv
      rcases hclosed u (hDC (hsub hu)) v huv with hv | hv
      · by_cases heq : v = x
        · exact Or.inr (List.mem_cons.mpr (Or.inl heq))
        · exact Or.inl (comp_closed u hu v (mem_erase.mpr ⟨heq,hv⟩) huv)
      · exact Or.inr (List.mem_cons_of_mem _ hv)
    · intro u hu hm
      obtain ⟨hne,huC⟩ := mem_erase.mp (hsub hu)
      exact (List.mem_cons.mp hm).elim hne (hdis u huC)
  · have hD : k ≤ D.card := by dsimp [D]; rw [card_erase_of_mem hx]; omega
    obtain ⟨A,hA,hcl,hkA,h2A⟩ := closed_chunk (G := G) hD
      (fun z hz => le_of_not_gt (fun h => hlarge ⟨z,hz,h⟩))
    let B := (stack.take k).toFinset
    let X := A ∪ insert x B
    have hB : B.card ≤ k := ((stack.take k).toFinset_card_le).trans (by simp [List.length_take])
    have hX : X.card ≤ A.card + (B.card+1) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _)
    refine ⟨A,X,hA.trans (hDC.trans hCS),card_pos.mp (by omega),h2A,subset_union_left,
      union_subset (hA.trans (hDC.trans hCS)) (insert_subset (hCS hx) ?_), ?_, by omega, by omega⟩
    · intro v hv
      exact hstackS v ((List.take_prefix _ _).subset (List.mem_toFinset.mp hv))
    · intro u hu v huv
      have huC := hDC (hA hu)
      rcases hclosed u huC v huv with hv | hv
      · by_cases heq : v = x
        · exact mem_union_right A (mem_insert.mpr (Or.inl heq))
        · exact mem_union_left _ (hcl u hu v (mem_erase.mpr ⟨heq,hv⟩) huv)
      · obtain ⟨p,hn,hp⟩ := (hc u huC x hx).simple
        exact mem_union_right A (mem_insert_of_mem (List.mem_toFinset.mpr
          (near_ancestor he hk hshort p hn hnd hpath (fun w hw => hdis w (hp w hw)) hv huv)))
termination_by C.card
decreasing_by exact hlt

/-- Start the search in any root component. A small root component needs no boundary. -/
private theorem expose (E : Edges V) (S : Finset V) (k : ℕ) (hl : Loopless E)
    (hs : Supported E S) (hk : 2 ≤ k) (hshort : Short E k) (hS : S.Nonempty) :
    ∃ A X : Finset V, A ⊆ S ∧ A.Nonempty ∧ A.card ≤ 2*k ∧ A ⊆ X ∧ X ⊆ S ∧
      (∀ u ∈ A, ∀ v, s(u,v) ∈ E → v ∈ X) ∧ X.card ≤ 4*k ∧ X.card ≤ 3*A.card := by
  classical
  let G : SimpleGraph V := { Adj := fun a b => s(a,b) ∈ E,
                             symm := ⟨fun _ _ h => Sym2.eq_swap ▸ h⟩, loopless := ⟨hl⟩ }
  change Exposed G S k
  obtain ⟨z,hz⟩ := hS
  let C := comp G S z
  have hzC : z ∈ C := root_mem_comp hz
  have hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C :=
    fun u hu v huv => comp_closed u hu v (hs _ huv v (Sym2.mem_mk_right _ _)) huv
  by_cases hbig : 2*k < C.card
  · exact descend (G := G) (fun h => h) hk hshort C z [] hbig hzC comp_conn comp_sub
      (by simp) (fun u hu v huv => Or.inl (hclosed u hu v huv)) (by simp) (by simp) (by simp)
  · exact ⟨C,C,comp_sub,⟨z,hzC⟩,by omega,Subset.rfl,comp_sub,hclosed,by omega,by omega⟩

end Sep

/-- The bounded vertex separator expected by the bag peeling recursion. -/
theorem hasSeparator {V : Type*} [Fintype V] : BagPeel.HasSeparator V := Sep.expose

end Erdos184.BackupExtraction
