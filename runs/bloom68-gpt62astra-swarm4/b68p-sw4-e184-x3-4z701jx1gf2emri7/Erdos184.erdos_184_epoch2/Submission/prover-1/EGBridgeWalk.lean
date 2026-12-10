import Submission.EGCost
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Cyclic vertex lists and simple cycle subgraphs

`cycleEdges` closes a list by repeating its *first* vertex. A nonempty closed walk
is therefore encoded by its support with the *last* vertex removed. Requiring
length at least three rules out walking over an edge and immediately back.
-/

namespace Erdos184.EG

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The zipped pairs in the support are precisely the edges traversed. -/
theorem walkEdges_support [DecidableEq (Sym2 V)] {u v : V} (w : G.Walk u v) :
    walkEdges w.support = w.edges.toFinset := by
  ext e
  simp only [walkEdges, List.mem_toFinset, List.map_zip_eq_zipWith, Walk.edges_eq_zipWith_support]
  rfl

private theorem isChain_of_walkEdges {p : List V}
    (h : ∀ e ∈ walkEdges p, e ∈ G.edgeSet) : p.IsChain G.Adj := by
  classical
  induction p using List.twoStepInduction with
  | nil => simp
  | singleton x => simp
  | cons_cons x y t _ ih =>
    have he : walkEdges (x :: y :: t) = insert s(x, y) (walkEdges (y :: t)) := by
      simp [walkEdges]
    rw [he] at h
    exact List.isChain_cons_cons.mpr ⟨h _ (Finset.mem_insert_self ..),
      ih y fun e he' ↦ h e (Finset.mem_insert_of_mem he')⟩

/-- Realize the complete closed vertex sequence, including the repeated endpoint. -/
theorem exists_isCycle_support_of_cycleEdges_subset {p : List V} (hp : p.Nodup) (hl : 3 ≤ p.length)
    (he : ∀ e ∈ cycleEdges p, e ∈ G.edgeSet) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.support = p ++ p.take 1 := by
  cases p with
  | nil => simp at hl
  | cons x t =>
    let l := (x :: t) ++ [x]
    have hn : l ≠ [] := by simp [l]
    have hchain : l.IsChain G.Adj := isChain_of_walkEdges he
    let w : G.Walk x x := (Walk.ofSupport l hn hchain).copy (by simp [l]) (by simp [l])
    have hs : w.support = l :=
      ((Walk.ofSupport l hn hchain).support_copy _ _).trans (Walk.support_ofSupport hn hchain)
    have hlen : 3 ≤ w.length := by
      have := w.length_support
      rw [hs] at this
      simp [l] at this hl
      omega
    refine ⟨x, w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩, hs⟩
    rw [Walk.isPath_def, w.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))]
    apply w.tail_support_perm_dropLast_support.nodup_iff.mpr
    simpa only [hs, l, List.dropLast_concat] using hp

/-- The witness uses precisely the listed edges. -/
theorem exists_isCycle_of_cycleEdges_subset [DecidableEq (Sym2 V)] {p : List V}
    (hp : p.Nodup) (hl : 3 ≤ p.length) (he : ∀ e ∈ cycleEdges p, e ∈ G.edgeSet) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.edges.toFinset = cycleEdges p := by
  obtain ⟨v, w, hw, hs⟩ := exists_isCycle_support_of_cycleEdges_subset hp hl he
  exact ⟨v, w, hw, by rw [← walkEdges_support w, hs]; rfl⟩

/-- Removing the repeated endpoint does not alter the edge set if read cyclically. -/
theorem cycleEdges_dropLast_support [DecidableEq (Sym2 V)] {v : V} {w : G.Walk v v}
    (hw : w.IsCycle) : cycleEdges w.support.dropLast = w.edges.toFinset := by
  have hlen : 3 ≤ w.support.dropLast.length := by simpa using hw.three_le_length
  have hn : w.support.dropLast ≠ [] := List.length_pos_iff.mp (by omega)
  have hone : w.support.dropLast.take 1 = [v] := by
    simp only [List.take_one, List.head?_eq_some_head hn, List.head_dropLast, w.head_support,
      Option.toList_some]
  have hclose : w.support.dropLast ++ [v] = w.support := by
    simpa only [w.getLast_support] using List.dropLast_concat_getLast w.support_ne_nil
  rw [cycleEdges, hone, hclose, walkEdges_support]

/-- Conversely, deleting the repeated endpoint gives an `IsPiece` witness. -/
theorem isPiece_of_isCycle [DecidableEq (Sym2 V)] {v : V} {w : G.Walk v v} (hw : w.IsCycle) :
    IsPiece w.edges.toFinset := .inr ⟨w.support.dropLast, hw.nodup_dropLast_support,
      by simpa using hw.three_le_length, cycleEdges_dropLast_support hw⟩

theorem isPiece_iff_card_or_isCycle [DecidableEq (Sym2 V)] {A : Edges V} (hA : ∀ e ∈ A, e ∈ G.edgeSet) :
    IsPiece A ↔ A.card = 1 ∨ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.edges.toFinset = A := by
  constructor
  · rintro (h | ⟨p, hp, hl, rfl⟩)
    · exact .inl h
    · exact .inr (exists_isCycle_of_cycleEdges_subset hp hl hA)
  · rintro (h | ⟨v, w, hw, rfl⟩)
    · exact .inl h
    · exact isPiece_of_isCycle hw

/-- A cycle is 2-regular on the vertex type of its subgraph (not on the ambient type). -/
theorem regular_two_toSubgraph_of_isCycle [Fintype V] {v : V} {w : G.Walk v v}
    [w.toSubgraph.coe.LocallyFinite] (hw : w.IsCycle) : w.toSubgraph.coe.IsRegularOfDegree 2 := by
  classical
  intro x
  rw [Subgraph.coe_degree, ← Subgraph.finset_card_neighborSet_eq_degree,
    ← Set.ncard_eq_toFinset_card']
  exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp x.property)

/-- In a finite connected 2-regular graph, one cycle covers *all vertices and edges*. -/
theorem exists_isCycle_toSubgraph_eq_top [Fintype V] [G.LocallyFinite] (hc : G.Connected)
    (hr : G.IsRegularOfDegree 2) : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.toSubgraph = ⊤ := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  have hcycles : G.IsCycles := by
    intro x _
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree, hr]
  have hn : (G.neighborSet v).Nonempty := (G.degree_pos_iff_exists_adj v).mp (by rw [hr]; decide)
  obtain ⟨w, hw, hverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (v := v) rfl hn
  have hall (x : V) : x ∈ w.toSubgraph.verts := by
    rw [hverts, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (hc x v)
  exact ⟨v, w, hw, top_unique ⟨fun x _ ↦ hall x,
    fun {x y} h ↦ (hw.adj_toSubgraph_iff_of_isCycles hcycles (hall x) y).mpr h⟩⟩

/-- Characterization on the original vertex type: the subgraph is literally `w.toSubgraph`. -/
theorem subgraph_cycle_iff_exists_isCycle [Fintype V] (H : G.Subgraph) [H.coe.LocallyFinite] :
    (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ↔
      ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.toSubgraph = H := by
  classical
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨v, w, hw, htop⟩ := exists_isCycle_toSubgraph_eq_top hc hr
    refine ⟨H.hom v, w.map H.hom, Walk.IsCycle.map H.hom_injective hw, ?_⟩
    rw [Walk.toSubgraph_map, htop, Subgraph.map_hom_top]
  · rintro ⟨v, w, hw, rfl⟩
    exact ⟨w.toSubgraph_connected.coe, regular_two_toSubgraph_of_isCycle hw⟩

end Erdos184.EG
