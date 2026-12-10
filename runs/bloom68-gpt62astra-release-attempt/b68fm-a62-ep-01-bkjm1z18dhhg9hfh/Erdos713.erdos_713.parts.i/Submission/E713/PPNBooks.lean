import Submission.E713.PrismCutDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A maximal packing records marked edges, not just distinct pairs of witnesses.
Two books may have the same witnesses, but a witness and a mark identify a book. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PPN

structure Book (V : Type) where
  left : V
  right : V
  rows : Finset V
  deriving DecidableEq, Fintype

variable {V : Type} [Fintype V]

def Book.edges (a : Book V) : Finset (Sym2 V) :=
  (a.rows.image fun z ↦ s(z,a.left)) ∪ (a.rows.image fun z ↦ s(z,a.right))

omit [Fintype V] in
theorem Book.edge_mem (a : Book V) {u v : V} (hu : u ∈ a.rows)
    (hv : a.left = v ∨ a.right = v) : s(u,v) ∈ a.edges := by
  rcases hv with rfl | rfl
  · exact mem_union_left _ (mem_image_of_mem _ hu)
  · exact mem_union_right _ (mem_image_of_mem _ hu)

structure Valid (G : SimpleGraph V) (s : ℕ) (a : Book V) : Prop where
  ne : a.left ≠ a.right
  size : a.rows.card = s
  adj : ∀ u ∈ a.rows, G.Adj u a.left ∧ G.Adj u a.right

structure Packing (G : SimpleGraph V) (s : ℕ) (B : Finset (Book V)) : Prop where
  valid : ∀ a ∈ B, Valid G s a
  sep : (B : Set (Book V)).PairwiseDisjoint Book.edges

variable {G : SimpleGraph V} {s : ℕ} {B : Finset (Book V)}

omit [Fintype V] in
theorem Packing.owner (P : Packing G s B) {i j : Book V} (hi : i ∈ B) (hj : j ∈ B)
    {u v : V} (hui : u ∈ i.rows) (huj : u ∈ j.rows)
    (hvi : i.left = v ∨ i.right = v) (hvj : j.left = v ∨ j.right = v) : i = j :=
  P.sep.elim hi hj (not_disjoint_iff.mpr ⟨s(u,v),i.edge_mem hui hvi,j.edge_mem huj hvj⟩)

def atRow (B : Finset (Book V)) (z : V) := B.filter fun b ↦ z ∈ b.rows

theorem Packing.row_bound (P : Packing G s B) (z : V) : (atRow B z).card ≤ Dmax G := by
  calc
    _ ≤ (G.neighborFinset z).card := by
      apply card_le_card_of_injOn Book.left
      · intro a ha
        obtain ⟨ha,hz⟩ := mem_filter.mp ha
        exact (G.mem_neighborFinset ..).mpr ((P.valid a ha).adj z hz).1
      · intro a ha b hb he
        obtain ⟨ha,hz⟩ := mem_filter.mp ha
        obtain ⟨hb,hz'⟩ := mem_filter.mp hb
        exact P.owner ha hb hz hz' (Or.inl he) (Or.inl rfl)
    _ = G.degree z := G.card_neighborFinset_eq_degree z
    _ ≤ _ := le_sup (f := fun w ↦ G.degree w) (mem_univ z)

/-- Delete the union of a maximal edge-disjoint packing. The remaining graph
still has all its vertices and has no pair with `s` common neighbors. -/
theorem maximal_packing (G : SimpleGraph V) (s : ℕ) (hs : 0 < s) :
    ∃ B : Finset (Book V), Packing G s B ∧ ∃ H : SimpleGraph V, H ≤ G ∧
      umax H ≤ s - 1 ∧ G.edgeFinset.card ≤ H.edgeFinset.card + 2 * B.card * s := by
  let choices := univ.filter (Packing G s)
  have he : Packing G s ∅ := ⟨by simp,by simp⟩
  obtain ⟨B,hB,hm⟩ := choices.exists_max_image card ⟨∅,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have P := (mem_filter.mp hB).2
  let E := B.biUnion Book.edges
  let H := G.deleteEdges E
  refine ⟨B,P,H,G.deleteEdges_le _,?_,?_⟩
  · apply Finset.sup_le; intro q hq
    by_contra! hlarge
    have hc : s ≤ (H.commonNeighbors q.1 q.2).toFinset.card := by
      simpa only [Set.toFinset_card,code,Nat.card_eq_fintype_card] using (show s ≤ code H q by omega)
    obtain ⟨S,hS,hsize⟩ := exists_subset_card_eq hc
    let a : Book V := ⟨q.1,q.2,S⟩
    have adj (u : V) (hu : u ∈ a.rows) : H.Adj u a.left ∧ H.Adj u a.right := by
      have h := H.mem_commonNeighbors.mp (Set.mem_toFinset.mp (hS hu))
      exact ⟨h.1.symm,h.2.symm⟩
    have va : Valid G s a := ⟨(mem_offDiag.mp hq).2.2,hsize,fun u hu ↦
      ⟨(deleteEdges_adj.mp (adj u hu).1).1,(deleteEdges_adj.mp (adj u hu).2).1⟩⟩
    have free : Disjoint a.edges E := by
      apply Finset.disjoint_left.mpr
      intro e he
      rcases mem_union.mp he with he | he <;> obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      · exact (deleteEdges_adj.mp (adj u hu).1).2
      · exact (deleteEdges_adj.mp (adj u hu).2).2
    have fresh : a ∉ B := by
      intro ha
      obtain ⟨u,hu⟩ := card_pos.mp (hs.trans_eq hsize.symm)
      have hu' := a.edge_mem hu (Or.inl rfl)
      exact Finset.disjoint_left.mp free hu' (mem_biUnion.mpr ⟨a,ha,hu'⟩)
    have P' : Packing G s (insert a B) := by
      constructor
      · intro b hb; rcases mem_insert.mp hb with rfl | h; exacts [va,P.valid _ h]
      · rw [coe_insert]; apply P.sep.insert_of_notMem fresh
        exact fun b hb ↦ free.mono_right (subset_biUnion_of_mem Book.edges hb)
    have hh := hm (insert a B) (mem_filter.mpr ⟨mem_univ _,P'⟩)
    simp [fresh] at hh
  · have hE : E.card ≤ 2 * B.card * s := calc
      _ ≤ ∑ a ∈ B, a.edges.card := card_biUnion_le
      _ ≤ ∑ _ ∈ B, (s+s) := by
        apply sum_le_sum; intro a ha
        exact (card_union_le ..).trans ((add_le_add card_image_le card_image_le).trans_eq
          (by rw [(P.valid a ha).size]))
      _ = _ := by simp; ring
    have hd := le_card_sdiff E G.edgeFinset
    dsimp only [H]
    rw [edgeFinset_deleteEdges]; omega

end Erdos713Partial.Prism.PPN
