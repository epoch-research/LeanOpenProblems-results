import Submission.GroupDefs

/-! # Local neighbor loss from deleting the edges of a partial routing -/

namespace EG184.GroupRoute

open SimpleGraph

universe u v w

variable {V : Type u} {I : Type v} {J : Type w}

/-- Lifting a walk from an edge-deleted graph preserves its edges and avoids every deleted edge. -/
theorem route_lift_delete {G : SimpleGraph V} {D : Set (Sym2 V)} {x y : V}
    (q : (G.deleteEdges D).Walk x y) :
    (q.mapLe (G.deleteEdges_le D)).edgeSet = q.edgeSet ∧
      Disjoint (q.mapLe (G.deleteEdges_le D)).edgeSet D := by
  rw [Walk.edgeSet_mapLe_eq_edgeSet]
  refine ⟨rfl, Set.disjoint_left.mpr fun e he => ?_⟩
  have h := q.edges_subset_edgeSet he
  rw [edgeSet_deleteEdges] at h
  exact h.2

/-- On a simple path, a visited vertex has at most two neighbors along the path. -/
private theorem path_neighbors_le_two {G : SimpleGraph V} {x y z : V} {q : G.Walk x y}
    (hq : q.IsPath) (hz : z ∈ q.support) : (q.toSubgraph.neighborSet z).ncard ≤ 2 := by
  by_cases hn : q.Nil
  · cases hn
    simp
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases h₀ : k = 0
  · simp [h₀, hq.neighborSet_toSubgraph_startpoint hn]
  by_cases hlast : k = q.length
  · simp [hlast, hq.neighborSet_toSubgraph_endpoint hn]
  exact (hq.ncard_neighborSet_toSubgraph_internal_eq_two h₀ (lt_of_le_of_ne hk hlast)).le

variable [DecidableEq V] [Fintype I]

/-- Once all requests have been processed, the reserved edge set is the union of their edge sets. -/
theorem used_univ_set (G : SimpleGraph V) (a b : I → V) (p : ∀ i, G.Walk (a i) (b i)) :
    (↑(used G a b Finset.univ p) : Set (Sym2 V)) = ⋃ i, (p i).edgeSet := by
  ext e
  simp [used]

variable {G : SimpleGraph V} {a b : I → V} {g : I → J} {s : Finset I}
  {p : ∀ i, G.Walk (a i) (b i)} {L h d : ℕ}

/-- Charge each path through `v` to an internal use, a start, or an end. -/
private theorem card_through_le (K : Packed G a b g s p L h)
    (end_load : ∀ v, (Finset.univ.filter (fun i => a i = v)).card +
      (Finset.univ.filter (fun i => b i = v)).card ≤ d) (v : V) :
    (s.filter fun i => v ∈ (p i).support).card ≤ h + d := by
  classical
  let mid := s.filter (fun i => v ∈ (p i).support ∧ v ≠ a i ∧ v ≠ b i)
  let starts := Finset.univ.filter (fun i => a i = v)
  let ends := Finset.univ.filter (fun i => b i = v)
  have cover : (s.filter fun i => v ∈ (p i).support) ⊆ mid ∪ (starts ∪ ends) := by
    intro i hi
    obtain ⟨his, hiv⟩ := Finset.mem_filter.mp hi
    simp only [mid, starts, ends, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : a i = v
    · exact Or.inr (Or.inl ha)
    by_cases hb : b i = v
    · exact Or.inr (Or.inr hb)
    exact Or.inl ⟨his, hiv, Ne.symm ha, Ne.symm hb⟩
  calc
    _ ≤ (mid ∪ (starts ∪ ends)).card := Finset.card_le_card cover
    _ ≤ mid.card + (starts ∪ ends).card := Finset.card_union_le _ _
    _ ≤ h + d := Nat.add_le_add (K.cap v) ((Finset.card_union_le starts ends).trans (end_load v))

/-- Deleting the reserved edges loses at most two neighbors for each old path through `v`. -/
theorem Packed.loss_le [∀ v, Fintype (G.neighborSet v)]
    [∀ v, Fintype ((G.deleteEdges (↑(used G a b s p) : Set (Sym2 V))).neighborSet v)]
    (K : Packed G a b g s p L h)
    (end_load : ∀ v, (Finset.univ.filter (fun i => a i = v)).card +
      (Finset.univ.filter (fun i => b i = v)).card ≤ d) (v : V) :
    (G.neighborFinset v \ (G.deleteEdges (↑(used G a b s p) : Set (Sym2 V))).neighborFinset v).card ≤
      2 * (h + d) := by
  classical
  let through := s.filter (fun i => v ∈ (p i).support)
  let near (i : I) := ((p i).finite_neighborSet_toSubgraph (w := v)).toFinset
  have cover : G.neighborFinset v \ (G.deleteEdges (↑(used G a b s p) : Set (Sym2 V))).neighborFinset v ⊆
      through.biUnion near := by
    intro w hw
    obtain ⟨hvw, hdel⟩ := Finset.mem_sdiff.mp hw
    have he : s(v, w) ∈ used G a b s p := by
      by_contra hmiss
      exact hdel ((mem_neighborFinset _ _ _).mpr (deleteEdges_adj.mpr
        ⟨(G.mem_neighborFinset v w).mp hvw, hmiss⟩))
    obtain ⟨i, his, hi⟩ := Finset.mem_biUnion.mp he
    have hei : s(v, w) ∈ (p i).edges := List.mem_toFinset.mp hi
    exact Finset.mem_biUnion.mpr ⟨i,
      Finset.mem_filter.mpr ⟨his, (p i).fst_mem_support_of_mem_edges hei⟩,
      ((p i).finite_neighborSet_toSubgraph (w := v)).mem_toFinset.mpr
        (Walk.adj_toSubgraph_iff_mem_edges.mpr hei)⟩
  calc
    _ ≤ (through.biUnion near).card := Finset.card_le_card cover
    _ ≤ through.card * 2 := Finset.card_biUnion_le_card_mul through near 2 fun i hi => by
      obtain ⟨his, hiv⟩ := Finset.mem_filter.mp hi
      exact (Set.ncard_eq_toFinset_card _ _).symm.le.trans (path_neighbors_le_two (K.path i his) hiv)
    _ = 2 * through.card := Nat.mul_comm _ _
    _ ≤ 2 * (h + d) := Nat.mul_le_mul_left _ (card_through_le K end_load v)

end EG184.GroupRoute
