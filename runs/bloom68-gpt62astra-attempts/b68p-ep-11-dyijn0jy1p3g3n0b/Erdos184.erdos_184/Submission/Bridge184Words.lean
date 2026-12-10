import Submission.Basic184

/-! # Realizing cycle and edge words as subgraphs

The vertex type of a realized piece consists of the vertices in the word, not
all vertices of the ambient graph. Its edge set is taken in the ambient `Sym2 V`.
-/

open SimpleGraph

namespace EG184

universe u
variable {V : Type u} {G : SimpleGraph V}

private theorem isChain_of_edges {p : List V} (he : ∀ e ∈ edges p, e ∈ G.edgeSet) :
    p.IsChain G.Adj := by
  induction p with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b t =>
      exact List.isChain_cons_cons.mpr ⟨G.mem_edgeSet.mp (he _ (.head _)),
        ih (fun e h ↦ he e (.tail _ h))⟩

private theorem edges_support {a b : V} (w : G.Walk a b) : edges w.support = w.edges := by
  induction w with
  | nil => rfl
  | cons h q ih =>
    rw [Walk.support_cons, Walk.edges_cons, ← ih]
    cases q <;> rfl

/-- A cycle word whose consecutive pairs are edges of `G` is exactly the
support of a cycle walk in `G`. -/
theorem exists_cycle_walk_of_word {p : List V} (hp : cycle p)
    (he : ∀ e ∈ edges p, e ∈ G.edgeSet) :
    ∃ a, ∃ w : G.Walk a a, w.support = p ∧ w.IsCycle := by
  obtain ⟨a, l, rfl, hn, hl⟩ := hp
  let q := Walk.ofSupport (a :: (l ++ [a])) (List.cons_ne_nil a _) (isChain_of_edges he)
  let w : G.Walk a a := q.copy rfl (List.getLast_append_singleton (a :: l))
  have hs : w.support = a :: (l ++ [a]) :=
    (q.support_copy rfl (List.getLast_append_singleton (a :: l))).trans
      (Walk.support_ofSupport _ (isChain_of_edges he))
  have hlen : 3 ≤ w.length := by
    have h := w.length_support
    rw [hs] at h
    simp only [List.length_cons, List.length_append] at h
    omega
  refine ⟨a, w, hs, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hlen⟩⟩
  rw [w.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), hs, List.tail_cons]
  exact List.nodup_append_comm.mpr hn

open scoped Classical in
private theorem coe_edgeFinset_card [Fintype V] (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective), Set.ncard_eq_toFinset_card']
  rfl

open scoped Classical in
/-- Realize a good word, preserving *both* its vertex set and its edge set. -/
theorem exists_subgraph_of_good [Fintype V] {p : List V} (hp : good p)
    (he : ∀ e ∈ edges p, e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, H.verts = {x | x ∈ p} ∧ H.edgeSet = {e | e ∈ edges p} ∧
      ((H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) := by
  rcases hp with h | h
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h
    have hab : G.Adj a b := G.mem_edgeSet.mp (he _ (by simp [edges]))
    refine ⟨G.subgraphOfAdj hab, ?_, ?_, Or.inr ?_⟩
    · ext x; simp
    · ext e; simp [edgeSet_subgraphOfAdj, edges]
    · simp [coe_edgeFinset_card, edgeSet_subgraphOfAdj]
  · obtain ⟨a, w, hs, hc⟩ := exists_cycle_walk_of_word h he
    refine ⟨w.toSubgraph, ?_, ?_, Or.inl ⟨w.toSubgraph_connected.coe, ?_⟩⟩
    · rw [Walk.verts_toSubgraph, hs]
    · ext e
      rw [w.mem_edges_toSubgraph, ← edges_support w, hs]
      rfl
    · intro x
      rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
      exact hc.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp x.property)

end EG184
