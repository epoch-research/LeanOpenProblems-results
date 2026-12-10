import Submission.RouteAll
import Submission.VisitDef

/-! # Edge-disjoint routes between the terminals of cluster visits -/

namespace Erdos184

open SimpleGraph Finset

open scoped Classical in
/-- Route each visit inside its word letter and the half opposite to its original path.
The four certificates for `T` are precisely the visit inputs to `visit_networks`. -/
theorem route_visits {V K : Type*} [Fintype V] [Fintype K]
    (G : SimpleGraph V) (cl : V → K) (col : V → Cell) {P : ℕ}
    (F : MonoFamily G col P) (W : FamilyWord F cl) (B : FamilyBridge F W)
    (p : Fin P × Bool → V) (n q : ℕ)
    (hq : 10 ^ 8 ≤ q) (h2 : n ≤ 2 * q ^ 100) (hk : Fintype.card K ≤ 2 * q ^ 4)
    (hrouter : ∀ k b, Dense.RobustRouter (Dense.router G (cell cl k) col b)
      ((cell cl k).filter fun v ↦ (col v).1 = b) (q ^ 10 + 2) (q ^ 58) (2 * (q ^ 62 + q ^ 42)))
    (hκ : ∀ z : Visit W, cl (entry B p z) = (W z.1).word z.2 ∧
      cl (exitPt B p z) = (W z.1).word z.2)
    (hh : ∀ z : Visit W, (col (entry B p z)).1 = !(col (F.p z.1).src).1 ∧
      (col (exitPt B p z)).1 = !(col (F.p z.1).src).1)
    (hcard : Fintype.card (Visit W) ≤ 2 * n * Fintype.card K)
    (hload : ∀ v, (univ.filter fun z : Visit W ↦ entry B p z = v).card +
      (univ.filter fun z : Visit W ↦ exitPt B p z = v).card ≤ q ^ 42) :
    ∃ T : Visit W → SimpleGraph V, (∀ z, T z ≤ G) ∧
      (Pairwise fun z z' ↦ Disjoint (T z) (T z')) ∧
      (∀ z x y, (T z).Adj x y → cl x = cl y ∧ (col x).1 = !(col (F.p z.1).src).1 ∧
        (col y).1 = !(col (F.p z.1).src).1 ∧ (col x).2 ≠ (col y).2) ∧
      ∀ z, (T z).Reachable (entry B p z) (exitPt B p z) := by
  classical
  let κ (z : Visit W) := (W z.1).word z.2
  let half (z : Visit W) := !(col (F.p z.1).src).1
  -- A coincident entry and exit are counted once, not twice, by the router.
  have load (v : V) : Dense.terminalLoad (entry B p) (exitPt B p) v ≤ q ^ 42 := by
    rw [Dense.terminalLoad, Finset.filter_or]
    exact (Finset.card_union_le ..).trans (hload v)
  obtain ⟨r, _, hd⟩ := Dense.route_all G cl col n q hq h2 hk hrouter
    (entry B p) (exitPt B p) κ half (fun z ↦ (hκ z).1) (fun z ↦ (hκ z).2)
    (fun z ↦ (hh z).1) (fun z ↦ (hh z).2) hcard load
  let T (z : Visit W) := (r z).toSubgraph.spanningCoe
  have inRouter (z : Visit W) : T z ≤ Dense.router G (cell cl (κ z)) col (half z) :=
    (r z).toSubgraph.spanningCoe_le
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro z x y h
    exact (inRouter z h).1
  · intro z z' hzz'
    apply SimpleGraph.disjoint_left.mpr
    intro x y h h'
    exact Finset.disjoint_left.mp (hd hzz')
      (List.mem_toFinset.mpr (Walk.adj_toSubgraph_iff_mem_edges.mp h))
      (List.mem_toFinset.mpr (Walk.adj_toSubgraph_iff_mem_edges.mp h'))
  · intro z x y h
    have ha := inRouter z h
    exact ⟨(mem_cell.mp ha.2.1).trans (mem_cell.mp ha.2.2.1).symm, ha.2.2.2⟩
  · intro z
    exact ((r z).mapToSubgraph.map (r z).toSubgraph.coeEmbeddingSpanningCoe.toHom).reachable

end Erdos184
