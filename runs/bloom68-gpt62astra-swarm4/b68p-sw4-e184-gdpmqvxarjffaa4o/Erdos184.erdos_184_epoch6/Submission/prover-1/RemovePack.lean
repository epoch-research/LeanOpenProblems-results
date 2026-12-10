import Submission.Piece

/-!
# Removing and restoring a list of pieces

`residual G L` keeps all vertices of `G`, deleting exactly the edges in `covered L`.
The deletion and degree lemmas do not require the list to be a pack. Disjointness is
used only when combining packs.
-/

namespace EG184

open SimpleGraph

variable {V : Type*}

/-- Every edge of a piece belongs to the original graph. -/
theorem Piece.edges_subset_edgeSet {G : SimpleGraph V} (p : Piece G) :
    (p.edges : Set (Sym2 V)) ⊆ G.edgeSet := by
  classical
  intro e he
  cases p with
  | single h =>
    obtain rfl := Finset.mem_singleton.mp he
    exact G.mem_edgeSet.mpr h
  | cycle C h => exact C.edges_subset_edgeSet (List.mem_toFinset.mp he)

/-- Coverage is a subset of the edge set, whether or not the pieces are disjoint. -/
theorem covered_subset_edgeSet (G : SimpleGraph V) (L : List (Piece G)) :
    (covered L : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨p, _, hep⟩ := mem_covered.mp he
  exact p.edges_subset_edgeSet hep

theorem covered_subset_edges (G : SimpleGraph V) (L : List (Piece G)) [Fintype G.edgeSet] :
    covered L ⊆ G.edgeFinset := fun _ he => mem_edgeFinset.mpr (covered_subset_edgeSet G L he)

@[simp] theorem covered_singleton {G : SimpleGraph V} (p : Piece G) : covered [p] = p.edges := by
  classical
  simp

@[simp] theorem isPack_singleton {G : SimpleGraph V} (p : Piece G) : IsPack [p] := by simp

theorem piece_single_cover {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    covered [Piece.single h] = {s(u, v)} := by simp

/-- Each vertex on a cycle is incident with an edge of that cycle. -/
theorem cycle_incident [DecidableEq V] {G : SimpleGraph V} {u : V} (C : G.Walk u u)
    (h : C.IsCycle) :
    ∀ v ∈ C.support.toFinset, ∃ w, G.Adj v w ∧ s(v, w) ∈ (Piece.cycle C h).edges := by
  intro v hv
  obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil h.not_nil).mp
    (List.mem_toFinset.mp hv)
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact ⟨w, C.adj_of_mem_edges he, by simpa only [Piece.edges_cycle, List.mem_toFinset] using he⟩

theorem covered_cycle_nonempty {G : SimpleGraph V} {u : V} (C : G.Walk u u) (h : C.IsCycle) :
    (covered [Piece.cycle C h]).Nonempty := by
  classical
  obtain ⟨w, _, he⟩ := cycle_incident C h u (List.mem_toFinset.mpr C.start_mem_support)
  exact ⟨s(u, w), by rwa [covered_singleton]⟩

/-- The spanning graph left after removing all edges of the pieces in `L`. -/
noncomputable def residual (G : SimpleGraph V) (L : List (Piece G)) : SimpleGraph V :=
  G.deleteEdges (covered L)

/-- In a decidable graph the finite-set and degree APIs work without opening `Classical`.
The fallback priority keeps the same enumerations as generic graph lemmas in classical contexts. -/
noncomputable instance (priority := 1) residualDecidableAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : List (Piece G)) : DecidableRel (residual G L).Adj :=
  inferInstanceAs (DecidableRel (G.deleteEdges (covered L)).Adj)

theorem residual_le (G : SimpleGraph V) (L : List (Piece G)) : residual G L ≤ G :=
  deleteEdges_le _

@[simp] theorem residual_adj (G : SimpleGraph V) (L : List (Piece G)) {v w : V} :
    (residual G L).Adj v w ↔ G.Adj v w ∧ s(v, w) ∉ covered L := deleteEdges_adj

@[simp] theorem residual_edgeSet (G : SimpleGraph V) (L : List (Piece G)) :
    (residual G L).edgeSet = G.edgeSet \ (covered L : Set (Sym2 V)) := edgeSet_deleteEdges _

@[simp] theorem residual_edgeFinset [DecidableEq V] (G : SimpleGraph V) (L : List (Piece G))
    [Fintype G.edgeSet] [Fintype (residual G L).edgeSet] :
    (residual G L).edgeFinset = G.edgeFinset \ covered L := by
  ext e
  simp only [mem_edgeFinset, residual_edgeSet, Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff]

/-- Deleting any nonempty coverage is a strict decrease in the number of edges. -/
theorem residual_edgeCard_lt (G : SimpleGraph V) (L : List (Piece G))
    [Fintype G.edgeSet] [Fintype (residual G L).edgeSet] (h : (covered L).Nonempty) :
    (residual G L).edgeFinset.card < G.edgeFinset.card := by
  classical
  rw [residual_edgeFinset]
  exact Finset.card_lt_card (Finset.sdiff_ssubset (covered_subset_edges G L) h)

theorem residual_degree_le (G : SimpleGraph V) (L : List (Piece G)) (v : V)
    [Fintype (G.neighborSet v)] [Fintype ((residual G L).neighborSet v)] :
    (residual G L).degree v ≤ G.degree v := degree_le_of_le (residual_le G L)

/-- An incident covered edge witnesses strict containment of the residual neighbor finset. -/
theorem residual_degree_lt (G : SimpleGraph V) (L : List (Piece G)) {v w : V}
    [Fintype (G.neighborSet v)] [Fintype ((residual G L).neighborSet v)]
    (h : s(v, w) ∈ covered L) : (residual G L).degree v < G.degree v := by
  have hsub : (residual G L).neighborFinset v ⊆ G.neighborFinset v :=
    Set.toFinset_subset_toFinset.mpr (neighborSet_mono (residual_le G L) v)
  apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
  have hadj : G.Adj v w := G.mem_edgeSet.mp (covered_subset_edgeSet G L h)
  refine ⟨w, (G.mem_neighborFinset v w).mpr hadj, ?_⟩
  simp only [mem_neighborFinset, residual_adj]
  exact fun hw => hw.2 h

/-- A vertex whose incident edges were all covered is isolated in the residual graph. -/
theorem residual_degree_zero (G : SimpleGraph V) (L : List (Piece G)) (v : V)
    [Fintype ((residual G L).neighborSet v)] (h : ∀ w, G.Adj v w → s(v, w) ∈ covered L) :
    (residual G L).degree v = 0 := by
  apply ((residual G L).degree_eq_zero v).mpr
  intro w hw
  obtain ⟨hadj, hkeep⟩ := (residual_adj G L).mp hw
  exact hkeep (h w hadj)

/-- Regard a piece of a spanning subgraph as a piece on the same vertices in the larger graph. -/
def Piece.mapLe {H G : SimpleGraph V} (i : H ≤ G) : Piece H → Piece G
  | .single h => .single (i h)
  | .cycle C h => .cycle (C.mapLe i) (h.mapLe i)

@[simp] theorem Piece.edges_mapLe {H G : SimpleGraph V} (i : H ≤ G) (p : Piece H) :
    (p.mapLe i).edges = p.edges := by
  cases p with
  | single h => rfl
  | cycle C h => simp only [Piece.mapLe, Piece.edges_cycle, Walk.edges_mapLe_eq_edges]

@[simp] theorem covered_mapLe {H G : SimpleGraph V} (i : H ≤ G) (M : List (Piece H)) :
    covered (M.map (Piece.mapLe i)) = covered M := by
  induction M with
  | nil => rfl
  | cons p M ih => simp only [List.map_cons, covered_cons, Piece.edges_mapLe, ih]

@[simp] theorem isPack_mapLe {H G : SimpleGraph V} (i : H ≤ G) (M : List (Piece H)) :
    IsPack (M.map (Piece.mapLe i)) ↔ IsPack M := by
  simp only [IsPack, List.pairwise_map, Piece.edges_mapLe]

/-- Put the pieces of the residual graph back into `G`, after the pieces originally removed. -/
noncomputable def appendResidual (G : SimpleGraph V) (L : List (Piece G))
    (M : List (Piece (residual G L))) : List (Piece G) :=
  L ++ M.map (Piece.mapLe (residual_le G L))

@[simp] theorem length_appendResidual (G : SimpleGraph V) (L : List (Piece G))
    (M : List (Piece (residual G L))) : (appendResidual G L M).length = L.length + M.length := by
  simp [appendResidual]

@[simp] theorem covered_appendResidual [DecidableEq V] (G : SimpleGraph V) (L : List (Piece G))
    (M : List (Piece (residual G L))) : covered (appendResidual G L M) = covered L ∪ covered M := by
  ext e
  simp only [appendResidual, covered_append, covered_mapLe, Finset.mem_union]

theorem disjoint_covered_residual (G : SimpleGraph V) (L : List (Piece G))
    (M : List (Piece (residual G L))) : Disjoint (covered L) (covered M) := by
  refine Finset.disjoint_left.mpr fun e he hem => ?_
  have hr := covered_subset_edgeSet (residual G L) M hem
  rw [residual_edgeSet] at hr
  exact hr.2 he

@[simp] theorem isPack_appendResidual (G : SimpleGraph V) (L : List (Piece G))
    (M : List (Piece (residual G L))) : IsPack (appendResidual G L M) ↔ IsPack L ∧ IsPack M := by
  simp only [appendResidual, isPack_append, isPack_mapLe, covered_mapLe, disjoint_covered_residual,
    and_true]

/-- An exact packing of the residual graph completes the original pack, with additive length. -/
theorem extend_residual_pack (G : SimpleGraph V) (L : List (Piece G))
    (M : List (Piece (residual G L))) [Fintype G.edgeSet] [Fintype (residual G L).edgeSet]
    (hL : IsPack L) (hM : IsPack M) (hcov : covered M = (residual G L).edgeFinset) :
    ∃ N : List (Piece G), IsPack N ∧ covered N = G.edgeFinset ∧ N.length = L.length + M.length := by
  classical
  refine ⟨appendResidual G L M, (isPack_appendResidual G L M).mpr ⟨hL, hM⟩, ?_,
    length_appendResidual G L M⟩
  rw [covered_appendResidual, hcov, residual_edgeFinset]
  exact Finset.union_sdiff_of_subset (covered_subset_edges G L)

end EG184
