import Submission.Sparse583

/-!
# Some bicyclic path decompositions

These are sufficient conditions, not the general bicyclic case. In particular,
when the edges outside a spanning forest form a single simple path, restoring
all of them costs only one path. This can succeed when restoring two edges as
separate paths does not.
-/

open SimpleGraph
open ForestSwitch583

namespace Bicyclic583

variable {V : Type*} {F G : SimpleGraph V}

/-- If the edges outside a subgraph are the edge set of one path, extend any
    path decomposition of the subgraph by at most one path. -/
theorem add_path_bound (hFG : F ≤ G) {D : Finset F.Subgraph}
    (hp : ∀ H ∈ D, Erdos583.IsPathSubgraph H) (hd : IsDecomposition F D)
    (P : PathData G) (hdisjoint : Disjoint F.edgeSet P.walk.edgeSet)
    (hcover : F.edgeSet ∪ P.walk.edgeSet = G.edgeSet) :
    ∃ E : Finset G.Subgraph,
      (∀ H ∈ E, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G E ∧
        E.card ≤ D.card + 1 := by
  classical
  have hex (H : ↥D) : ∃ Q : PathData F, H.val = Q.walk.toSubgraph := by
    obtain ⟨a, b, w, hw, heq⟩ := hp H.val H.property
    exact ⟨⟨a, b, w, hw⟩, heq⟩
  choose Q hQ using hex
  let old (K : ↥D) : PathData G :=
    ⟨(Q K).first, (Q K).last, (Q K).walk.mapLe hFG, (Q K).simple.mapLe hFG⟩
  have oldEdges (K : ↥D) : (old K).walk.edgeSet = K.val.edgeSet := by
    change ((Q K).walk.mapLe hFG).edgeSet = K.val.edgeSet
    rw [Walk.edgeSet_mapLe_eq_edgeSet, hQ K, Walk.edgeSet_toSubgraph]
  have oldOld (K L : ↥D) (hKL : K ≠ L) :
      Disjoint (old K).walk.edgeSet (old L).walk.edgeSet := by
    rw [oldEdges, oldEdges]
    exact hd.1 K.property L.property (fun heq => hKL (Subtype.ext heq))
  have oldNew (K : ↥D) : Disjoint (old K).walk.edgeSet P.walk.edgeSet := by
    rw [oldEdges]
    apply Set.disjoint_left.mpr
    intro e he heP
    exact (Set.disjoint_left.mp hdisjoint) (K.val.edgeSet_subset he) heP
  let R : (↥D ⊕ Unit) → PathData G := fun i =>
    match i with
    | .inl K => old K
    | .inr _ => P
  have hdisj : ∀ i j, i ≠ j → Disjoint (R i).walk.edgeSet (R j).walk.edgeSet := by
    intro i j hij
    cases i with
    | inl K =>
      cases j with
      | inl L => exact oldOld K L (fun h => hij (congrArg Sum.inl h))
      | inr _ => exact oldNew K
    | inr u =>
      cases j with
      | inl K => exact (oldNew K).symm
      | inr v => cases u; cases v; exact (hij rfl).elim
  have hcov : (⋃ i, (R i).walk.edgeSet) = G.edgeSet := by
    ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact (R i).walk.edges_subset_edgeSet hi
    · intro he
      rw [← hcover] at he
      rcases he with heF | heP
      · have heD : e ∈ ⋃ H ∈ D, H.edgeSet := hd.2.symm ▸ heF
        simp only [Set.mem_iUnion] at heD
        obtain ⟨H, hH, heH⟩ := heD
        let K : ↥D := ⟨H, hH⟩
        refine ⟨Sum.inl K, ?_⟩
        change e ∈ (old K).walk.edgeSet
        rw [oldEdges]
        exact heH
      · exact ⟨Sum.inr (), heP⟩
  obtain ⟨E, hE, hdec, hc⟩ := indexed_paths_to_decomposition R hdisj hcov
  refine ⟨E, hE, hdec, ?_⟩
  have hidx : Fintype.card (↥D ⊕ Unit) = D.card + 1 := by simp [Fintype.card_sum]
  rw [hidx] at hc
  exact hc

/-- A spanning forest plus a single edge-disjoint path satisfies the bound if
    the forest has the parity budget for one additional path. The extra path
    may contain more than one edge. -/
theorem forest_plus_path_satisfies_spec [Fintype V] (G F : SimpleGraph V)
    (hFG : F ≤ G) (hF : F.IsAcyclic) (P : PathData G)
    (hdisjoint : Disjoint F.edgeSet P.walk.edgeSet)
    (hcover : F.edgeSet ∪ P.walk.edgeSet = G.edgeSet)
    (hbudget : 2 ≤ (ForestPlus583.evenVertices F).card + Fintype.card V % 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  obtain ⟨D, hp, hd, he⟩ := forest_exact_odd F hF
  obtain ⟨E, hE, hdec, hc⟩ := add_path_bound hFG hp hd P hdisjoint hcover
  have hsum : (oddVertices F).card + (ForestPlus583.evenVertices F).card =
      Fintype.card V := Finset.card_add_card_compl _
  have hq := Nat.le_ceil ((Fintype.card V : ℚ) / 2)
  have hn : Fintype.card V ≤ 2 * ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
    have hq' : (Fintype.card V : ℚ) ≤
        (2 : ℚ) * (⌈(Fintype.card V : ℚ) / 2⌉₊ : ℚ) := by linarith
    exact_mod_cast hq'
  exact ⟨E, hE, hdec, by omega⟩

/-- A convenient deletion form: if removing the edges of a simple path leaves
    a forest with the one-path parity budget, the original graph satisfies the
    bound. In particular, this applies to two adjacent extra edges. -/
theorem delete_path_of_even_forest [Fintype V] (G : SimpleGraph V)
    (P : PathData G) (hF : (G.deleteEdges P.walk.edgeSet).IsAcyclic)
    (hbudget : 2 ≤ (ForestPlus583.evenVertices (G.deleteEdges P.walk.edgeSet)).card +
      Fintype.card V % 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  apply forest_plus_path_satisfies_spec G (G.deleteEdges P.walk.edgeSet)
    (SimpleGraph.deleteEdges_le _) hF P
  · apply Set.disjoint_left.mpr
    intro e he heP
    have he' : e ∈ G.edgeSet \ P.walk.edgeSet := by
      simpa only [SimpleGraph.edgeSet_deleteEdges] using he
    exact he'.2 heP
  · ext e
    simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨he, _⟩ | he)
      · exact he
      · exact P.walk.edges_subset_edgeSet he
    · intro he
      by_cases heP : e ∈ P.walk.edgeSet
      · exact Or.inr heP
      · exact Or.inl ⟨he, heP⟩
  · exact hbudget

/-- In a connected graph with at most `|V|+1` edges, any spanning tree whose
    even-degree budget pays for two restored edges certifies the bound. -/
theorem two_extra_edges_of_even_tree [Fintype V] (G T : SimpleGraph V)
    (hTG : T ≤ G) (hT : T.IsTree)
    (hcount : Nat.card G.edgeSet ≤ Fintype.card V + 1)
    (hbudget : 4 ≤ (ForestPlus583.evenVertices T).card + Fintype.card V % 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  have hcount' : G.edgeFinset.card ≤ Fintype.card V + 1 := by
    simpa only [edgeFinset_card, Nat.card_eq_fintype_card] using hcount
  have hsubset : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hTG
  let extra : Finset (Sym2 V) := G.edgeFinset \ T.edgeFinset
  have hsum : extra.card + T.edgeFinset.card = G.edgeFinset.card := by
    simpa [extra, Finset.union_eq_left.mpr hsubset] using
      (Finset.card_sdiff_add_card G.edgeFinset T.edgeFinset)
  have htree := hT.card_edgeFinset
  have hsmall : extra.card ≤ 2 := by omega
  have hdel : G.deleteEdges (extra : Set (Sym2 V)) = T := by
    apply le_antisymm
    · intro u v huv
      have hg : G.Adj u v := (SimpleGraph.deleteEdges_adj.mp huv).1
      have hn := (SimpleGraph.deleteEdges_adj.mp huv).2
      by_contra ht
      have hm : s(u,v) ∈ extra := by simp [extra, hg, ht]
      exact hn hm
    · intro u v huv
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hTG huv, ?_⟩
      simp [extra, huv]
  apply ForestPlus583.forest_plus_edges_satisfies_spec G extra
  · rw [hdel]
    exact hT.isAcyclic
  · rw [hdel]
    omega

end Bicyclic583
