import Submission.Proof.UnbalancedCycle.BFS

/-! Degree flow between actual BFS levels and four paid expansion steps. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open SimpleGraph Finset Fintype
namespace UnbalancedCycle
universe u
variable {V : Type u} [Fintype V]
noncomputable section
open scoped Classical

lemma bfsLayer_zero_edges_le (G : SimpleGraph V) (r : V) :
    (bfsLayerGraph G r 0).edgeFinset.card ≤ (bfsLevel G r 1).card := by
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges'
    (bfsLayerGraph_bipartite G r 0)]
  calc
    ∑ v ∈ bfsLevel G r (0 + 1), (bfsLayerGraph G r 0).degree v ≤
        ∑ v ∈ bfsLevel G r (0 + 1), 1 := by
      apply sum_le_sum
      intro v hv
      have := SimpleGraph.isBipartiteWith_degree_le' (bfsLayerGraph_bipartite G r 0) hv
      simpa [bfsLevel_zero] using this
    _ = (bfsLevel G r 1).card := by simp

lemma bfsLayer_edges_le_all (G : SimpleGraph V) (r : V) (hfree : (cycleGraph 8).Free G)
    {i : ℕ} (hi : i ≤ 3) :
    (bfsLayerGraph G r i).edgeFinset.card ≤
      7 * ((bfsLevel G r i).card + (bfsLevel G r (i + 1)).card) := by
  by_cases hi0 : i = 0
  · subst i
    have := bfsLayer_zero_edges_le G r
    simp only [Nat.zero_add]
    omega
  · exact bfsLayer_edges_le G r hfree (by omega) hi

lemma bfs_degree_le (G : SimpleGraph V) (r : V) (c : V → Bool)
    (hcolor : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y)
    {i : ℕ} (hi : 1 ≤ i) {v : V} (hv : v ∈ bfsLevel G r i) :
    G.degree v ≤ (bfsLayerGraph G r (i - 1)).degree v + (bfsLayerGraph G r i).degree v := by
  have hv' := mem_bfsLevel.mp hv
  have hsub : G.neighborFinset v ⊆
      (bfsLayerGraph G r (i - 1)).neighborFinset v ∪ (bfsLayerGraph G r i).neighborFinset v := by
    intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hwr : G.Reachable r w := hv'.1.trans hadj.reachable
    have hne := adj_dist_ne c hcolor hv'.1 hadj
    rcases hadj.diff_dist_adj (u := r) with hsame | hnext | hprev
    · exact (hne hsame.symm).elim
    · apply mem_union.mpr
      right
      apply (SimpleGraph.mem_neighborFinset _ _ _).mpr
      change G.Adj v w ∧ _
      refine ⟨hadj, Or.inl ⟨hv, ?_⟩⟩
      exact mem_bfsLevel.mpr ⟨hwr, by omega⟩
    · apply mem_union.mpr
      left
      apply (SimpleGraph.mem_neighborFinset _ _ _).mpr
      change G.Adj v w ∧ _
      refine ⟨hadj, Or.inr ⟨?_, ?_⟩⟩
      · exact mem_bfsLevel.mpr ⟨hv'.1, by omega⟩
      · exact mem_bfsLevel.mpr ⟨hwr, by omega⟩
  have h := (card_le_card hsub).trans (card_union_le _ _)
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using h

/-- Purely arithmetic expansion; constants are intentionally loose. -/
lemma growth_step {t a b c e f : ℕ} (ht : 1 ≤ t) (hab : a ≤ b)
    (he : e ≤ 7 * (a + b)) (hf : f ≤ 7 * (b + c))
    (hflow : 32 * t * b ≤ e + f) : t * b ≤ c := by
  have h1 : e ≤ 14 * b := by omega
  have ht' : 7 * t + 21 ≤ 32 * t := by omega
  have hmul := Nat.mul_le_mul_right b ht'
  nlinarith

end
end UnbalancedCycle
