import Submission.PathCoverCounting

/-!
# Elementary physical forest operations

Auxiliary graph results for the matching-and-helper path-cover construction.
These statements are about `SimpleGraph` walks, leaves and single-edge surgery.
-/

open SimpleGraph
set_option linter.style.openClassical false

open scoped BigOperators Classical

namespace PhysicalPathCover

section GraphLemmas

variable {V : Type*} {G : SimpleGraph V}

/-- A graph with at most one neighbor at each vertex has no cycle. -/
theorem acyclic_of_unique_neighbor
    (h : ∀ x y z, G.Adj x y → G.Adj x z → y = z) : G.IsAcyclic := by
  intro x p hp
  exact hp.snd_ne_penultimate
    (h x p.snd p.penultimate (p.adj_snd hp.not_nil)
      (p.adj_penultimate hp.not_nil).symm)

/-- Delete the first edge of the unique path from `v` to `e`.
The vertex `e` is then disconnected from `v`. -/
theorem exists_separating_neighbor (hG : G.IsAcyclic) {v e : V}
    (hne : v ≠ e) (hr : G.Reachable v e) :
    ∃ z, G.Adj v z ∧ ¬(G.deleteEdges {s(v, z)}).Reachable e v := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  cases p with
  | nil => exact (hne rfl).elim
  | @cons v z e hvz q =>
    have hnot : v ∉ q.support := (Walk.cons_isPath_iff _ _).mp hp |>.2
    have hedge : s(v, z) ∉ q.edges := fun h => hnot (q.fst_mem_support_of_mem_edges h)
    have hq : (G.deleteEdges {s(v, z)}).Reachable z e :=
      reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hedge⟩
    refine ⟨z, hvz, fun hev => ?_⟩
    exact (isAcyclic_iff_forall_adj_isBridge.mp hG hvz) (hq.trans hev).symm

/-- Adding an edge inside components unreachable from `a` cannot make an
unreachable `b` reachable from `a`. -/
theorem not_reachable_sup_edge {a b x y : V}
    (hx : ¬G.Reachable a x) (hy : ¬G.Reachable a y)
    (hb : ¬G.Reachable a b) : ¬(G ⊔ edge x y).Reachable a b := by
  have aux {z : V} (hz : Relation.ReflTransGen (G ⊔ edge x y).Adj a z) :
      G.Reachable a z := by
    induction hz with
    | refl => exact .rfl
    | @tail c d _ hcd ih =>
      rcases hcd with hcd | hcd
      · exact ih.trans hcd.reachable
      · simp only [edge_adj] at hcd
        rcases hcd with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exact (hx ih).elim
        · exact (hy ih).elim
  exact fun hr => hb (aux ((reachable_iff_reflTransGen a b).mp hr))

variable [Fintype V] [DecidableRel G.Adj]

/-- Handshaking and the tree edge count imply exactly two leaves in a
nontrivial tree with maximum degree two. -/
theorem tree_two_leaves (hG : G.IsTree)
    (hpos : ∀ v, 0 < G.degree v) (hdeg : ∀ v, G.degree v ≤ 2) :
    (Finset.univ.filter fun v => G.degree v = 1).card = 2 := by
  classical
  have hs : (∑ v, G.degree v) +
      (Finset.univ.filter fun v => G.degree v = 1).card = 2 * Fintype.card V := by
    calc
      _ = ∑ v, (G.degree v + if G.degree v = 1 then 1 else 0) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ _v : V, 2 := by
        apply Finset.sum_congr rfl
        intro v _
        have := hpos v
        have := hdeg v
        split_ifs <;> omega
      _ = _ := by simp [Nat.mul_comm]
  have he := hG.card_edgeFinset
  have hd := G.sum_degrees_eq_twice_card_edges
  omega

/-- Taking a component does not change any of its vertex degrees. -/
theorem component_degree (c : G.ConnectedComponent) (v : c) :
    c.toSimpleGraph.degree v = G.degree v := by
  classical
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact {
    toFun := fun w => ⟨w.val.val, w.property⟩
    invFun := fun w => ⟨⟨w.val, c.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

/-- A simple path joining two leaves in a graph of maximum degree two
contains its whole connected component, including every edge of that component. -/
theorem leaf_path_component {e f : V} (p : G.Walk e f) (hp : p.IsPath)
    (hef : e ≠ f) (he : G.degree e = 1) (hf : G.degree f = 1)
    (hdeg : ∀ x, G.degree x ≤ 2) :
    (∀ x, x ∈ p.support ↔ G.Reachable e x) ∧
    (∀ x y, p.toSubgraph.Adj x y ↔ G.Adj x y ∧ G.Reachable e x) := by
  classical
  have hn : ¬p.Nil := Walk.not_nil_of_ne hef
  have hncard (x : V) : (G.neighborSet x).ncard = G.degree x := by
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def]
    rfl
  have hfull : ∀ x ∈ p.toSubgraph.verts, ∀ y, G.Adj x y → p.toSubgraph.Adj x y := by
    intro x hx y hxy
    have hle : (G.neighborSet x).ncard ≤ (p.toSubgraph.neighborSet x).ncard := by
      rw [hncard]
      by_cases hxe : x = e
      · subst x
        rw [hp.neighborSet_toSubgraph_startpoint hn, Set.ncard_singleton, he]
      · by_cases hxf : x = f
        · subst x
          rw [hp.neighborSet_toSubgraph_endpoint hn, Set.ncard_singleton, hf]
        · obtain ⟨n, hn', hnl⟩ := Walk.mem_support_iff_exists_getVert.mp
            (p.mem_verts_toSubgraph.mp hx)
          have hn0 : n ≠ 0 := by
            intro hn0
            subst n
            simp only [Walk.getVert_zero] at hn'
            exact hxe hn'.symm
          have hnlen : n < p.length := by
            apply lt_of_le_of_ne hnl
            intro hnl'
            rw [hnl', Walk.getVert_length] at hn'
            exact hxf hn'.symm
          rw [← hn', hp.ncard_neighborSet_toSubgraph_internal_eq_two hn0 hnlen]
          exact hdeg _
    have heq := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x) hle
    change y ∈ p.toSubgraph.neighborSet x
    rw [heq]
    exact hxy
  have hs (x : V) : x ∈ p.support ↔ G.Reachable e x := by
    constructor
    · intro hx
      exact (p.takeUntil x hx).reachable
    · intro hr
      exact p.mem_verts_toSubgraph.mp
        (hr.mem_subgraphVerts hfull p.start_mem_verts_toSubgraph)
  refine ⟨hs, ?_⟩
  intro x y
  exact ⟨fun h => ⟨p.toSubgraph.adj_sub h,
      (hs x).mp (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h))⟩,
    fun h => hfull x (p.mem_verts_toSubgraph.mpr ((hs x).mpr h.2)) y h.1⟩

end GraphLemmas

end PhysicalPathCover
