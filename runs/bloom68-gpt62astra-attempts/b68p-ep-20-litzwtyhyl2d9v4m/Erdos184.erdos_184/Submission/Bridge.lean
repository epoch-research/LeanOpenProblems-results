import Submission.Base

/-! # Realizing edge packings as graph decompositions -/

namespace EG184

open SimpleGraph

section
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- The edge set of a walk, in the vertex-list representation used by `Pack`. -/
private theorem pathEdges_support [DecidableEq V] {u v : V} (w : G.Walk u v) :
    pathEdges w.support = w.edges.toFinset := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    simp only [Walk.support_cons, Walk.edges_cons, List.toFinset_cons, ← ih]
    rw [← w.cons_tail_support]
    rfl

variable [Fintype V]

/-- A singleton ambient edge set also counts as one edge on the subgraph's own vertex type. -/
private theorem card_one_of_edgeSet_singleton (H : G.Subgraph) {e : Sym2 V}
    (he : H.edgeSet = {e}) : H.coe.edgeFinset.card = 1 := by
  calc
    H.coe.edgeFinset.card = H.coe.edgeSet.ncard := by
      rw [← H.coe.coe_edgeFinset, Set.ncard_coe_finset]
    _ = (Sym2.map (Subtype.val : H.verts → V) '' H.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = 1 := by rw [H.image_coe_edgeSet_coe, he, Set.ncard_singleton]

private theorem chain_of_pathEdges [DecidableEq V] (p : List V) (hp : pathEdges p ⊆ G.edgeFinset) :
    p.IsChain G.Adj := by
  induction p with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b l =>
      change insert s(a,b) (pathEdges (b :: l)) ⊆ G.edgeFinset at hp
      exact .cons_cons (mem_edgeFinset.mp (hp (Finset.mem_insert_self ..)))
        (ih ((Finset.subset_insert ..).trans hp))

/-- Closing a nodup vertex list of length at least three realizes exactly its cycle edges. -/
private theorem cycle_piece [DecidableEq V] (p : List V) (hn : p.Nodup) (hl : 3 ≤ p.length)
    (hsub : cycleEdges p ⊆ G.edgeFinset) :
    ∃ H : G.Subgraph, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = (cycleEdges p : Set (Sym2 V)) := by
  cases p with
  | nil => simp at hl
  | cons a l =>
    let q := (a :: l) ++ [a]
    have hadj : q.IsChain G.Adj := chain_of_pathEdges q hsub
    let w : G.Walk a a := (Walk.ofSupport q (by simp [q]) hadj).copy rfl (by simp [q])
    have hs : w.support = q :=
      (Walk.support_copy _ _ _).trans (Walk.support_ofSupport _ hadj)
    have hlen : 3 ≤ w.length := by
      have he := w.length_support
      rw [hs] at he
      simp [q] at he hl
      omega
    have hnn : ¬ w.Nil := fun h => (by omega : w.length ≠ 0) h.length_eq_zero
    have hcyc : w.IsCycle := by
      refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hlen⟩
      rw [w.support_tail_of_not_nil hnn, hs]
      change (l ++ [a]).Nodup
      exact List.nodup_append_comm.mpr hn
    refine ⟨w.toSubgraph, ⟨w.toSubgraph_connected.coe, ?_⟩, ?_⟩
    · intro v
      rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
      exact hcyc.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp v.property)
    · change w.toSubgraph.edgeSet = ↑(pathEdges q)
      rw [← hs, pathEdges_support]
      ext e
      simp only [w.mem_edges_toSubgraph, Finset.mem_coe, List.mem_toFinset]

private def Piece (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

/-- The decomposition invariant for a packing of only part of the ambient edge set. -/
private def PartialDecomp (G : SimpleGraph V) (E : Edges V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, Piece H) ∧
    (D : Set G.Subgraph).PairwiseDisjoint (fun H => H.edgeSet) ∧
    (⋃ H ∈ (D : Set G.Subgraph), H.edgeSet) = (E : Set (Sym2 V)) ∧ D.card ≤ k

private theorem partial_singleton {E : Edges V} (H : G.Subgraph) (hH : Piece H)
    (he : H.edgeSet = (E : Set (Sym2 V))) : PartialDecomp G E 1 := by
  exact ⟨{H}, by simpa using hH, by simp, by simpa using he, by simp⟩

variable [DecidableEq V]

private theorem partial_union {E F : Edges V} {k l : ℕ} (hd : Disjoint E F)
    (hE : PartialDecomp G E k) (hF : PartialDecomp G F l) : PartialDecomp G (E ∪ F) (k + l) := by
  obtain ⟨D, hD, hdD, hcD, hnD⟩ := hE
  obtain ⟨D', hD', hdD', hcD', hnD'⟩ := hF
  refine ⟨D ∪ D', ?_, ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add hnD hnD')⟩
  · intro H hH
    exact (Finset.mem_union.mp hH).elim (hD H) (hD' H)
  · rw [Finset.coe_union]
    apply hdD.union hdD'
    intro H hH J hJ _
    apply (Finset.disjoint_coe.mpr hd).mono
    · rw [← hcD]
      exact Set.subset_biUnion_of_mem hH
    · rw [← hcD']
      exact Set.subset_biUnion_of_mem hJ
  · simp only [Finset.coe_union, Set.biUnion_union, hcD, hcD']

private theorem pack_partial {E : Edges V} {k : ℕ} (hp : Pack E k) :
    E ⊆ G.edgeFinset → PartialDecomp G E k := by
  induction hp with
  | empty => exact fun _ => ⟨∅, by simp, by simp, by simp, by simp⟩
  | single a b =>
    intro hsub
    have hab : G.Adj a b := mem_edgeFinset.mp (hsub (Finset.mem_singleton_self _))
    let H := G.subgraphOfAdj hab
    have he : H.edgeSet = {s(a,b)} := edgeSet_subgraphOfAdj hab
    exact partial_singleton H (.inr (card_one_of_edgeSet_singleton H he)) (by simpa using he)
  | cycle p hn hl =>
    intro hsub
    obtain ⟨H, hH, he⟩ := cycle_piece p hn hl hsub
    exact partial_singleton H (.inl hH) he
  | union _ _ hd ihE ihF =>
    intro hsub
    exact partial_union hd (ihE (Finset.subset_union_left.trans hsub))
      (ihF (Finset.subset_union_right.trans hsub))
  | weaken _ hle ih =>
    intro hsub
    obtain ⟨D, hD, hd, he, hk⟩ := ih hsub
    exact ⟨D, hD, hd, he, hk.trans hle⟩

end

open scoped Classical in
/-- A cost certificate for the full edge set gives a cycle-or-edge decomposition of that cost. -/
theorem pack_decomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hp : Pack G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      SimpleGraph.IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨D, hD, hd, he, hk⟩ := pack_partial (G := G) hp Finset.Subset.rfl
  exact ⟨D, hD, ⟨hd, he.trans G.coe_edgeFinset⟩, hk⟩

end EG184
