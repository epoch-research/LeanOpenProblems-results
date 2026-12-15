import Submission.AdaptiveReserve184ResearchGraph
import Submission.AdaptiveReserve184ResearchBase

/-!
# Kernel-checked twelve-vertex joint reservoir counterexample

This file instantiates the graph theorem in `AdaptiveReserve184ResearchGraph`
with the explicit finite graph in `AdaptiveReserve184ResearchBase`.  It
checks 2-connectivity, an all-odd spanning tree with connected all-odd
complement, the nonexistence of any compatible all-odd reserve, and a
separate two-edge reserve with a valid path/link and cycle partition.

The result is an obstruction to the all-odd strategy only; it does not
prove or disprove the unrestricted Erdős 184 conjecture.  The dense
2-sum amplification remains a paper proof in the companion note.
-/

open scoped BigOperators
open AdaptiveReserve184ResearchBase
namespace AdaptiveReserve184ResearchConcrete

theorem tree_no_loops : ∀ v : V, ¬ Adj treeEdges v v := by decide
theorem source_no_loops : ∀ v : V, ¬ Adj sourceEdges v v := by decide

def graphOf (E : Finset Edge) (noLoops : ∀ v : V, ¬ Adj E v v) : SimpleGraph V where
  Adj := Adj E
  symm := ⟨by
    intro u v h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨noLoops⟩

instance (E : Finset Edge) (noLoops : ∀ v : V, ¬ Adj E v v) :
    DecidableRel (graphOf E noLoops).Adj := inferInstanceAs (DecidableRel (Adj E))

def baseGraph : SimpleGraph V := graphOf graphEdges graph_no_loops
def treeGraph : SimpleGraph V := graphOf treeEdges tree_no_loops
def sourceGraph : SimpleGraph V := graphOf sourceEdges source_no_loops

instance : DecidableRel baseGraph.Adj := inferInstanceAs (DecidableRel (Adj graphEdges))
instance : DecidableRel treeGraph.Adj := inferInstanceAs (DecidableRel (Adj treeEdges))
instance : DecidableRel sourceGraph.Adj := inferInstanceAs (DecidableRel (Adj sourceEdges))

theorem graphOf_degree (E : Finset Edge) (h : ∀ v : V, ¬ Adj E v v) (v : V) :
    (graphOf E h).degree v = degree E v := by
  rw [SimpleGraph.degree, (graphOf E h).neighborFinset_eq_filter]
  rfl

theorem baseDegree (v : V) : baseGraph.degree v = degree graphEdges v :=
  graphOf_degree graphEdges graph_no_loops v

theorem baseTriangle : ∀ u v w : V,
    ¬ (baseGraph.Adj u v ∧ baseGraph.Adj v w ∧ baseGraph.Adj w u) := by
  exact graph_triangle_free

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem baseEdgeCard : baseGraph.edgeFinset.card = 23 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem treeEdgeCard : treeGraph.edgeFinset.card = 11 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem source_edge_complement :
    baseGraph.edgeFinset \ treeGraph.edgeFinset = sourceGraph.edgeFinset := by decide

theorem treeConnected : treeGraph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable treeGraph).mpr
  refine ⟨0, fun v => ?_⟩
  apply (SimpleGraph.reachable_iff_reflTransGen 0 v).mpr
  exact tree_reaches_all v

theorem sourceConnected : sourceGraph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable sourceGraph).mpr
  refine ⟨0, fun v => ?_⟩
  apply (SimpleGraph.reachable_iff_reflTransGen 0 v).mpr
  exact source_reaches_all v

theorem treeIsTree : treeGraph.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨treeConnected, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, treeEdgeCard,
    Nat.card_eq_fintype_card]
  decide

theorem treeLe : treeGraph ≤ baseGraph := by
  rw [SimpleGraph.le_iff_adj]
  decide

theorem treeAllOdd (v : V) : treeGraph.degree v % 2 = 1 := by
  change (graphOf treeEdges tree_no_loops).degree v % 2 = 1
  rw [graphOf_degree]
  exact tree_odd v

theorem sourceAllOdd (v : V) : sourceGraph.degree v % 2 = 1 := by
  change (graphOf sourceEdges source_no_loops).degree v % 2 = 1
  rw [graphOf_degree]
  exact source_odd v


/-- Every edge that survives deletion avoids the deleted vertex and was
originally an edge of the base graph. -/
theorem erased_adj (d u v : V) (h : Adj (eraseVertex graphEdges d) u v) :
    u ≠ d ∧ v ≠ d ∧ baseGraph.Adj u v := by
  rcases h with h | h
  · simp only [eraseVertex, Finset.mem_filter] at h
    exact ⟨h.2.1, h.2.2, Or.inl h.1⟩
  · simp only [eraseVertex, Finset.mem_filter] at h
    exact ⟨h.2.2, h.2.1, Or.inr h.1⟩

theorem reach_in_induced (d : V) {x y : V} (hx : x ≠ d)
    (h : Relation.ReflTransGen (Adj (eraseVertex graphEdges d)) x y) :
    ∃ hy : y ≠ d, Relation.ReflTransGen (baseGraph.induce {v | v ≠ d}).Adj
      ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | @tail b c hxb hbc ih =>
      obtain ⟨hb, ih⟩ := ih
      have hstep := erased_adj d b c hbc
      refine ⟨hstep.2.1, ih.tail ?_⟩
      exact hstep.2.2

/-- The graph remains connected after deleting any vertex. -/
theorem base_two_connected : ∀ d : V, (baseGraph.induce {v | v ≠ d}).Connected := by
  intro d
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨punctureRoot d, punctureRoot_ne d⟩, ?_⟩
  intro v
  apply (SimpleGraph.reachable_iff_reflTransGen _ _).mpr
  obtain ⟨_, h⟩ := reach_in_induced d (punctureRoot_ne d)
    (punctured_root_reachable d v.val v.property)
  exact h

theorem baseEven (v : V) : baseGraph.degree v % 2 = 0 := by
  rw [baseDegree, graph_degrees v]
  split <;> decide

theorem baseMax (v : V) : baseGraph.degree v ≤ 4 := by
  rw [baseDegree, graph_degrees v]
  split <;> decide

theorem baseGirth : ∀ (w : V) (C : baseGraph.Walk w w), C.IsCycle → 4 ≤ C.length :=
  AdaptiveReserve184ResearchGraph.triangle_free_girth_four baseTriangle

theorem baseSmall : 2 * baseGraph.edgeFinset.card < 4 * Fintype.card V := by
  rw [baseEdgeCard]
  decide

/-- The class excluded below is nonempty: the chosen reserve is a spanning
tree, and its complement is connected; both have odd degrees everywhere. -/
theorem odd_spanning_tree_and_connected_odd_complement :
    treeGraph ≤ baseGraph ∧ treeGraph.IsTree ∧
    (∀ x, treeGraph.degree x % 2 = 1) ∧
    baseGraph.edgeFinset \ treeGraph.edgeFinset = sourceGraph.edgeFinset ∧
    sourceGraph.Connected ∧ (∀ x, sourceGraph.degree x % 2 = 1) :=
  ⟨treeLe, treeIsTree, treeAllOdd, source_edge_complement, sourceConnected, sourceAllOdd⟩

/-- For this explicit 12-vertex graph, *no* all-odd reserve can have an
edge-disjoint path/cycle source partition whose path endpoints are linked
edge-disjointly in the reserve.  Vertices of different walks may intersect.
The statement imposes no size bound on the reserve or the partition. -/
theorem base_no_odd_reserve_path_cycle_partition
    (p q : ℕ) (R : Finset (Sym2 V))
    (u v : Fin p → V) (P Q : ∀ i, baseGraph.Walk (u i) (v i))
    (a : Fin q → V) (C : ∀ j, baseGraph.Walk (a j) (a j))
    (hends : ∀ i, u i ≠ v i) (hp : ∀ i, (P i).IsPath)
    (hq : ∀ i, (Q i).IsPath) (hc : ∀ j, (C j).IsCycle)
    (hRsub : R ⊆ baseGraph.edgeFinset)
    (hsource : baseGraph.edgeFinset \ R =
      (Finset.univ.biUnion (fun j => (C j).edges.toFinset)) ∪
      (Finset.univ.biUnion (fun i => (P i).edges.toFinset)))
    (hCdisP : Disjoint (Finset.univ.biUnion (fun j => (C j).edges.toFinset))
      (Finset.univ.biUnion (fun i => (P i).edges.toFinset)))
    (hPdis : ∀ i j, i ≠ j → Disjoint (P i).edges.toFinset (P j).edges.toFinset)
    (hQdis : ∀ i j, i ≠ j → Disjoint (Q i).edges.toFinset (Q j).edges.toFinset)
    (hCdis : ∀ i j, i ≠ j → Disjoint (C i).edges.toFinset (C j).edges.toFinset)
    (hQside : ∀ i, (Q i).edges.toFinset ⊆ R)
    (hRodd : ∀ x, AdaptiveReserve184ResearchGraph.ideg R x % 2 = 1) : False := by
  exact AdaptiveReserve184ResearchGraph.no_odd_reserve_path_cycle_partition
    p q 4 R u v P Q a C hends hp hq hc hRsub hsource hCdisP hPdis hQdis hCdis hQside
    baseEven hRodd baseMax baseGirth baseSmall

/-- The explicit escape reserve is a two-edge star. -/
def goodReserve : Finset (Sym2 V) := {s(0, 6), s(0, 1)}

def sourceOne : baseGraph.Walk 0 6 :=
  SimpleGraph.Walk.ofSupport [0, 8, 2, 1, 7, 3, 9, 5, 11, 10, 4, 6] (by decide) (by decide)
def sourceTwo : baseGraph.Walk 0 1 :=
  SimpleGraph.Walk.ofSupport [0, 5, 4, 3, 2, 6, 7, 8, 9, 10, 1] (by decide) (by decide)
def linkOne : baseGraph.Walk 0 6 :=
  SimpleGraph.Walk.ofSupport [0, 6] (by decide) (by decide)
def linkTwo : baseGraph.Walk 0 1 :=
  SimpleGraph.Walk.ofSupport [0, 1] (by decide) (by decide)

theorem goodPaths : sourceOne.IsPath ∧ sourceTwo.IsPath ∧ linkOne.IsPath ∧ linkTwo.IsPath := by
  simp only [SimpleGraph.Walk.isPath_def]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem goodReserveFacts :
    goodReserve.card = 2 ∧ goodReserve ⊆ baseGraph.edgeFinset ∧
    Disjoint sourceOne.edges.toFinset sourceTwo.edges.toFinset ∧
    sourceOne.edges.toFinset ∪ sourceTwo.edges.toFinset = baseGraph.edgeFinset \ goodReserve ∧
    linkOne.edges.toFinset ⊆ goodReserve ∧ linkTwo.edges.toFinset ⊆ goodReserve ∧
    Disjoint linkOne.edges.toFinset linkTwo.edges.toFinset := by decide


def escapeCycleOne : baseGraph.Walk 0 0 := sourceOne.append linkOne.reverse
def escapeCycleTwo : baseGraph.Walk 0 0 := sourceTwo.append linkTwo.reverse

theorem escapeCyclesSimple : escapeCycleOne.IsCycle ∧ escapeCycleTwo.IsCycle := by
  simp only [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem escapeCyclesPartition :
    Disjoint escapeCycleOne.edges.toFinset escapeCycleTwo.edges.toFinset ∧
    escapeCycleOne.edges.toFinset ∪ escapeCycleTwo.edges.toFinset = baseGraph.edgeFinset := by
  decide

theorem goodReserveDegreeAtZero : AdaptiveReserve184ResearchGraph.ideg goodReserve 0 = 2 := by
  decide

#print axioms goodReserveDegreeAtZero
#print axioms baseEdgeCard
#print axioms baseDegree
#print axioms treeIsTree
#print axioms base_two_connected
#print axioms odd_spanning_tree_and_connected_odd_complement
#print axioms base_no_odd_reserve_path_cycle_partition
#print axioms goodPaths
#print axioms goodReserveFacts
#print axioms escapeCyclesSimple
#print axioms escapeCyclesPartition
end AdaptiveReserve184ResearchConcrete
