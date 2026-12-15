import Submission.ForestPlus583

/-!
# A sparse case of Erdős 583

A connected graph with at most as many edges as vertices becomes a forest
when at most one edge is deleted. Consequently, it admits the required path
edge decomposition. This is a restricted case, not the full conjecture.
-/

open SimpleGraph

namespace Sparse583

/-- Every connected finite graph with at most `|V|` edges satisfies the
specified path-decomposition bound. -/
theorem connected_edges_le_vertices {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hcount : Nat.card G.edgeSet ≤ Fintype.card V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  have hcount' : G.edgeFinset.card ≤ Fintype.card V := by
    simpa only [edgeFinset_card, Nat.card_eq_fintype_card] using hcount
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hsubset : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hTG
  let extra : Finset (Sym2 V) := G.edgeFinset \ T.edgeFinset
  have hsum : extra.card + T.edgeFinset.card = G.edgeFinset.card := by
    simpa [extra, Finset.union_eq_left.mpr hsubset] using
      (Finset.card_sdiff_add_card G.edgeFinset T.edgeFinset)
  have htree := hT.card_edgeFinset
  have hsmall : extra.card ≤ 1 := by omega
  by_cases hempty : extra = ∅
  · have hGT : G ≤ T := by
      intro u v huv
      by_contra hnot
      have hmem : s(u,v) ∈ extra := by
        simp [extra, huv, hnot]
      simp [hempty] at hmem
    exact ForestSwitch583.forest_satisfies_spec G (hT.isAcyclic.anti hGT)
  · have hcard : extra.card = 1 := by
      have hp : 0 < extra.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
    have hdel : G.deleteEdges {e} ≤ T := by
      intro u v huv
      have hg : G.Adj u v := (SimpleGraph.deleteEdges_adj.mp huv).1
      have hne : s(u,v) ≠ e := by
        simpa using (SimpleGraph.deleteEdges_adj.mp huv).2
      by_contra hnot
      have hmem : s(u,v) ∈ extra := by
        simp [extra, hg, hnot]
      rw [he] at hmem
      exact hne (Finset.mem_singleton.mp hmem)
    exact ForestPlus583.forest_plus_one_satisfies_spec G e (hT.isAcyclic.anti hdel)

end Sparse583
