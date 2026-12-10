import FormalConjecturesUtil

/-! # Bipartite subgraphs retaining half of every degree -/

open scoped BigOperators
namespace Erdos571.Regularization
variable {V : Type*}
private def cutGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ c v ≠ c w
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩
private theorem cutGraph_le (G : SimpleGraph V) (c : V → Bool) : cutGraph G c ≤ G :=
  fun _ _ h => h.1
private theorem cutGraph_isBipartite (G : SimpleGraph V) (c : V → Bool) :
    (cutGraph G c).IsBipartite := by
  let C : (cutGraph G c).Coloring Bool := ⟨c, fun h => h.2⟩
  simpa using C.colorable
open scoped Classical in
private theorem cutGraph_flip_deleteIncidenceSet
    (G : SimpleGraph V) (c : V → Bool) (v : V) :
    (cutGraph G (Function.update c v (!c v))).deleteIncidenceSet v =
      (cutGraph G c).deleteIncidenceSet v := by
  ext x y
  by_cases hx : x = v <;> by_cases hy : y = v <;>
    simp [SimpleGraph.deleteIncidenceSet_adj, cutGraph, Function.update, hx, hy]
variable [Fintype V]
open scoped Classical in
private theorem cutGraph_degree_add_flip
    (G : SimpleGraph V) (c : V → Bool) (v : V) :
    (cutGraph G c).degree v + (cutGraph G (Function.update c v (!c v))).degree v =
      G.degree v := by
  have hbefore : (cutGraph G c).neighborFinset v =
      (G.neighborFinset v).filter (fun w => c v ≠ c w) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    rfl
  have hafter : (cutGraph G (Function.update c v (!c v))).neighborFinset v =
      (G.neighborFinset v).filter (fun w => ¬(c v ≠ c w)) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    by_cases hw : w = v
    · subst w
      simp [cutGraph]
    · simp [cutGraph, Function.update, hw]
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [hbefore, hafter]
  exact Finset.card_filter_add_card_filter_not _
open scoped Classical in
theorem exists_bipartite_subgraph_degree (G : SimpleGraph V) :
    ∃ H ≤ G, H.IsBipartite ∧ ∀ v, G.degree v ≤ 2 * H.degree v := by
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool))
    (fun c => (cutGraph G c).edgeFinset.card) Finset.univ_nonempty
  refine ⟨cutGraph G c, cutGraph_le G c, cutGraph_isBipartite G c, ?_⟩
  intro v
  have hmax := hc (Function.update c v (!c v)) (Finset.mem_univ _)
  have hdelete := congrArg (fun H : SimpleGraph V => H.edgeFinset.card)
    (cutGraph_flip_deleteIncidenceSet G c v)
  have heBefore := (cutGraph G c).card_edgeFinset_deleteIncidenceSet v
  have heAfter :=
    (cutGraph G (Function.update c v (!c v))).card_edgeFinset_deleteIncidenceSet v
  have hbefore := (cutGraph G c).degree_le_card_edgeFinset v
  have hafter := (cutGraph G (Function.update c v (!c v))).degree_le_card_edgeFinset v
  have hsum := cutGraph_degree_add_flip G c v
  simp only [SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card] at hmax hdelete heBefore heAfter hbefore hafter
  omega
open scoped Classical in
theorem card_edgeFinset_le_twice_of_degree_le_twice {G H : SimpleGraph V}
    (hdeg : ∀ v, G.degree v ≤ 2 * H.degree v) :
    G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  have hsum : (∑ v, G.degree v) ≤ ∑ v, 2 * H.degree v :=
    Finset.sum_le_sum (fun v _ => hdeg v)
  rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges,
    H.sum_degrees_eq_twice_card_edges] at hsum
  omega
open scoped Classical in
theorem minDegree_le_twice_of_degree_le_twice {G H : SimpleGraph V}
    (hdeg : ∀ v, G.degree v ≤ 2 * H.degree v) :
    G.minDegree ≤ 2 * H.minDegree := by
  cases isEmpty_or_nonempty V
  · simp
  · obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
    rw [hv]
    exact (G.minDegree_le_degree v).trans (hdeg v)
open scoped Classical in
theorem exists_bipartite_subgraph_card_edgeFinset (G : SimpleGraph V) :
    ∃ H ≤ G, H.IsBipartite ∧ G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  obtain ⟨H, hHG, hH, hdeg⟩ := exists_bipartite_subgraph_degree G
  exact ⟨H, hHG, hH, card_edgeFinset_le_twice_of_degree_le_twice hdeg⟩
open scoped Classical in
theorem exists_bipartite_subgraph_bounds (G : SimpleGraph V) :
    ∃ H ≤ G, H.IsBipartite ∧
      (∀ v, G.degree v ≤ 2 * H.degree v) ∧
      G.edgeFinset.card ≤ 2 * H.edgeFinset.card ∧
      G.minDegree ≤ 2 * H.minDegree ∧ H.maxDegree ≤ G.maxDegree := by
  obtain ⟨H, hHG, hH, hdeg⟩ := exists_bipartite_subgraph_degree G
  exact ⟨H, hHG, hH, hdeg, card_edgeFinset_le_twice_of_degree_le_twice hdeg,
    minDegree_le_twice_of_degree_le_twice hdeg, SimpleGraph.maxDegree_mono hHG⟩
open scoped Classical in
theorem isBalanced_of_degree_le_twice {G H : SimpleGraph V} (hHG : H ≤ G)
    (hdeg : ∀ v, G.degree v ≤ 2 * H.degree v)
    {K : ℝ} (hK : 0 ≤ K) (hG : G.IsBalanced K) : H.IsBalanced (2 * K) := by
  have hmin : (G.minDegree : ℝ) ≤ 2 * (H.minDegree : ℝ) := by
    exact_mod_cast minDegree_le_twice_of_degree_le_twice hdeg
  have hmax : (H.maxDegree : ℝ) ≤ G.maxDegree := by
    exact_mod_cast SimpleGraph.maxDegree_mono hHG
  change (G.maxDegree : ℝ) ≤ K * G.minDegree at hG
  change (H.maxDegree : ℝ) ≤ (2 * K) * H.minDegree
  calc
    (H.maxDegree : ℝ) ≤ G.maxDegree := hmax
    _ ≤ K * G.minDegree := hG
    _ ≤ K * (2 * H.minDegree) := mul_le_mul_of_nonneg_left hmin hK
    _ = (2 * K) * H.minDegree := by ring
open scoped Classical in
theorem exists_bipartite_subgraph_isBalanced (G : SimpleGraph V)
    {K : ℝ} (hK : 0 ≤ K) (hG : G.IsBalanced K) :
    ∃ H ≤ G, H.IsBipartite ∧ H.IsBalanced (2 * K) ∧
      G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  obtain ⟨H, hHG, hH, hdeg⟩ := exists_bipartite_subgraph_degree G
  exact ⟨H, hHG, hH, isBalanced_of_degree_le_twice hHG hdeg hK hG,
    card_edgeFinset_le_twice_of_degree_le_twice hdeg⟩
end Erdos571.Regularization
