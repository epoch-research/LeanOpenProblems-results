import Submission.Basic

/-! # Realizing abstract edge partitions by subgraphs -/

namespace EG

open SimpleGraph

variable {V : Type*}

open scoped Classical in
/-- All ambient edges are simple and supported on the full vertex set. -/
theorem good_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Good Finset.univ G.edgeFinset := by
  intro a b he
  exact ⟨(G.mem_edgeSet.mp (mem_edgeFinset.mp he)).ne, Finset.mem_univ _, Finset.mem_univ _⟩

private theorem coe_edge_card {G : SimpleGraph V} (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  exact (Set.ncard_eq_toFinset_card' _).symm

private theorem links_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    links p.support = p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.support_cons, Walk.edges_cons, ← ih]
    cases p <;> rfl

variable [Fintype V]

section
variable (G : SimpleGraph V)

-- Use the usual finite-vertex instance, as when this formula is stated for
-- an arbitrary graph and then applied to `H.coe`. The transported subgraph
-- instance gives equal degrees, but not definitionally equal ones.
attribute [-instance] Subgraph.coeFiniteAt in
open scoped Classical in
private abbrev IsPiece (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

private theorem edge_piece {a b : V} (hab : G.Adj a b) :
    ∃ H : G.Subgraph, IsPiece G H ∧ H.edgeSet = ↑({s(a,b)} : ES V) := by
  refine ⟨G.subgraphOfAdj hab, .inr ?_, by simp⟩
  rw [coe_edge_card, edgeSet_subgraphOfAdj, Set.ncard_singleton]

/-- The induction invariant uses edge sets in the ambient vertex type, so it
also describes partitions of proper subsets of the graph's edges. -/
private def Realizable (E : ES V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPiece G H) ∧
    (D : Set G.Subgraph).PairwiseDisjoint (fun H ↦ H.edgeSet) ∧
    (⋃ H ∈ (D : Set G.Subgraph), H.edgeSet) = ↑E ∧ D.card ≤ k

private theorem realizable_singleton {E : ES V}
    (h : ∃ H : G.Subgraph, IsPiece G H ∧ H.edgeSet = ↑E) : Realizable G E 1 := by
  obtain ⟨H, hP, he⟩ := h
  exact ⟨{H}, by simpa using hP, by simp, by simpa using he, by simp⟩

end

variable [DecidableEq V] (G : SimpleGraph V)

open scoped Classical in
private theorem chain_of_links :
    ∀ w : List V, (links w).toFinset ⊆ G.edgeFinset → w.IsChain G.Adj
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: l, h => by
    rw [links, List.toFinset_cons, Finset.insert_subset_iff] at h
    exact List.isChain_cons_cons.mpr
      ⟨G.mem_edgeSet.mp (mem_edgeFinset.mp h.1), chain_of_links (b :: l) h.2⟩

open scoped Classical in
/-- Closing a simple word repeats its head once. Removing the initial vertex
leaves a nodup tail, and the length bound excludes a two-step backtrack. -/
private theorem walk_of_ring {w : List V} (hn : w.Nodup) (hl : 3 ≤ w.length)
    (hE : (ring w).toFinset ⊆ G.edgeFinset) :
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ p.edges = ring w := by
  cases w with
  | nil => simp at hl
  | cons a l =>
    let word := (a :: l) ++ [a]
    have hne : word ≠ [] := by simp [word]
    have hc : word.IsChain G.Adj := chain_of_links G word hE
    let p : G.Walk a a := (Walk.ofSupport word hne hc).copy (by simp [word]) (by simp [word])
    have hs : p.support = word :=
      (Walk.support_copy (Walk.ofSupport word hne hc) _ _).trans (Walk.support_ofSupport hne hc)
    have hp : 3 ≤ p.length := by
      have hlen := p.length_support
      simp only [hs, word, List.length_append, List.length_singleton] at hlen
      omega
    refine ⟨a, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hp⟩, ?_⟩
    · rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), hs]
      change (l ++ [a]).Nodup
      exact List.nodup_append_comm.mpr hn
    · rw [← links_support p, hs]
      rfl

open scoped Classical in
private theorem cycle_piece {w : List V} (hn : w.Nodup) (hl : 3 ≤ w.length)
    (hE : (ring w).toFinset ⊆ G.edgeFinset) :
    ∃ H : G.Subgraph, IsPiece G H ∧ H.edgeSet = ↑(ring w).toFinset := by
  obtain ⟨_, p, hcy, he⟩ := walk_of_ring G hn hl hE
  refine ⟨p.toSubgraph, .inl ⟨p.toSubgraph_connected.coe, ?_⟩, ?_⟩
  · intro v
    rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcy.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.property)
  · ext e
    simp only [p.mem_edges_toSubgraph, he, Finset.mem_coe, List.mem_toFinset]

open scoped Classical in
private theorem realizable_of_part {E : ES V} {k : ℕ} (h : Part E k)
    (hE : E ⊆ G.edgeFinset) : Realizable G E k := by
  induction h with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | edge a b _ =>
    have hab : G.Adj a b :=
      G.mem_edgeSet.mp (mem_edgeFinset.mp (hE (Finset.mem_singleton_self _)))
    exact realizable_singleton G (edge_piece G hab)
  | cycle w hn hl => exact realizable_singleton G (cycle_piece G hn hl hE)
  | union hd _ _ ih₁ ih₂ =>
    obtain ⟨A, hPA, hdA, hA, hkA⟩ := ih₁ (Finset.subset_union_left.trans hE)
    obtain ⟨B, hPB, hdB, hB, hkB⟩ := ih₂ (Finset.subset_union_right.trans hE)
    refine ⟨A ∪ B, ?_, ?_, ?_, (Finset.card_union_le ..).trans (Nat.add_le_add hkA hkB)⟩
    · intro H hH
      exact (Finset.mem_union.mp hH).elim (hPA H) (hPB H)
    · rw [Finset.coe_union]
      apply hdA.union hdB
      intro H hH K hK _
      apply (Finset.disjoint_coe.mpr hd).mono
      · rw [← hA]
        exact Set.subset_biUnion_of_mem hH
      · rw [← hB]
        exact Set.subset_biUnion_of_mem hK
    · rw [Finset.coe_union, Set.biUnion_union, hA, hB, Finset.coe_union]
  | weaken _ hle ih =>
    obtain ⟨D, hP, hd, hD, hk⟩ := ih hE
    exact ⟨D, hP, hd, hD, hk.trans hle⟩

attribute [-instance] Subgraph.coeFiniteAt in
open scoped Classical in
/-- Realize an abstract partition of the ambient edges as an edge decomposition
by connected 2-regular subgraphs and single-edge subgraphs. -/
theorem spec_of_part {k : ℕ} (h : Part G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      SimpleGraph.IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨D, hP, hd, hD, hk⟩ := realizable_of_part G h (Finset.Subset.refl _)
  exact ⟨D, hP, ⟨hd, hD.trans G.coe_edgeFinset⟩, hk⟩

end EG
