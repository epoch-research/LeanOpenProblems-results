import Submission.CycleSubgraph
import Submission.DecompositionUnion

/-! Basic cycle extraction in even-degree finite graphs.
Compiled and axiom-audited by prover-30. Depends on two shared modules with the
same names. Main bound is only 3*D.card ≤ |E|, NOT the conjectured linear-in-|V| bound.
-/

namespace SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma IsAcyclic.exists_degree_eq_one_of_ne_bot (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ v, G.degree v = 1 := by
  classical
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hne
  let : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hnil : ¬p.Nil := by
    have hlength := hmax a b hab.toWalk (.of_adj hab)
    rw [Walk.not_nil_iff_lt_length]
    exact Nat.lt_of_succ_le (by simpa using hlength)
  refine ⟨u, ?_⟩
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨p.snd, p.adj_snd hnil, fun w hadj ↦ ?_⟩
  apply hG.eq_snd_of_adj_start hp hadj
  by_contra hnot
  have hpath : (p.cons hadj.symm).IsPath := hp.cons hnot
  have hlength := hmax w v (p.cons hadj.symm) hpath
  simp only [Walk.length_cons] at hlength
  omega

lemma IsAcyclic.eq_bot_of_even_degree (hG : G.IsAcyclic)
    (heven : ∀ v, Even (G.degree v)) : G = ⊥ := by
  by_contra hne
  obtain ⟨v, hv⟩ := hG.exists_degree_eq_one_of_ne_bot hne
  simpa [hv] using heven v

lemma exists_cycle_of_even_degree_of_ne_bot (heven : ∀ v, Even (G.degree v))
    (hne : G ≠ ⊥) : ∃ v : V, ∃ p : G.Walk v v, p.IsCycle := by
  by_contra h
  have ha : G.IsAcyclic := by
    intro v p hp
    exact h ⟨v, p, hp⟩
  exact hne (ha.eq_bot_of_even_degree heven)

lemma Walk.IsCycle.even_degree_spanningCoe_toSubgraph {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) (u : V) : Even (p.toSubgraph.spanningCoe.degree u) := by
  by_cases hu : u ∈ p.toSubgraph.verts
  · have hdegree : p.toSubgraph.spanningCoe.degree u = 2 := by
      rw [Subgraph.degree_spanningCoe, Subgraph.degree, Set.fintypeCard_eq_ncard]
      exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hu)
    simp [hdegree]
  · have hdegree : p.toSubgraph.spanningCoe.degree u = 0 := by
      rw [Subgraph.degree_spanningCoe]
      exact Subgraph.degree_of_notMem_verts hu
    simp [hdegree]

lemma even_degree_sdiff_of_even {H : SimpleGraph V} (hHG : H ≤ G)
    (hG : ∀ v, Even (G.degree v)) (hH : ∀ v, Even (H.degree v)) :
    ∀ v, Even ((G \ H).degree v) := by
  intro v
  have hdegree : (G \ H).degree v + H.degree v = G.degree v := by
    simp only [degree, neighborFinset_sdiff]
    apply Finset.card_sdiff_add_card_eq_card
    intro w hw
    exact (mem_neighborFinset G v w).mpr (hHG ((mem_neighborFinset H v w).mp hw))
  have hgv := Nat.even_iff.mp (hG v)
  have hhv := Nat.even_iff.mp (hH v)
  apply Nat.even_iff.mpr
  omega

omit [Fintype V] in
lemma IsDecomposition.insert_sdiff {C : G.Subgraph}
    {D : Finset (G \ C.spanningCoe).Subgraph} (hD : IsDecomposition (G \ C.spanningCoe) D) :
    IsDecomposition G (insert C (promoteDecomposition sdiff_le D)) := by
  constructor
  · rw [Finset.coe_insert]
    apply (hD.promote_pairwiseDisjoint sdiff_le).insert
    intro K hK _
    obtain ⟨L, hL, rfl⟩ := (mem_promoteDecomposition sdiff_le D K).mp hK
    have hd : Disjoint C.spanningCoe (G \ C.spanningCoe) := disjoint_sdiff_self_right
    exact (disjoint_edgeSet.mpr hd).mono (by rfl) L.edgeSet_subset
  · calc
      (⋃ K ∈ insert C (promoteDecomposition sdiff_le D), K.edgeSet) =
          C.edgeSet ∪ (⋃ K ∈ promoteDecomposition sdiff_le D, K.edgeSet) := by
            ext e
            simp
      _ = C.edgeSet ∪ (G \ C.spanningCoe).edgeSet := by
        rw [hD.promote_iUnion sdiff_le]
      _ = G.edgeSet := by
        rw [edgeSet_sdiff, Subgraph.edgeSet_spanningCoe]
        ext e
        have hsub := C.edgeSet_subset
        aesop

lemma Walk.IsTrail.spanningCoe_toSubgraph_edgeFinset_card {u w : V} {p : G.Walk u w}
    (hp : p.IsTrail) : p.toSubgraph.spanningCoe.edgeFinset.card = p.length := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
    Subgraph.edgeSet_spanningCoe, p.edgeSet_toSubgraph]
  simp only [Walk.edgeSet, ← List.coe_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

/-- Every finite even-degree graph decomposes into simple cycles. The elementary
edge-count estimate here is deliberately not a linear-in-vertices estimate. -/
lemma exists_cycle_decomposition_of_even_degree (G : SimpleGraph V)
    (heven : ∀ v, Even (G.degree v)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ 3 * D.card ≤ G.edgeFinset.card := by
  classical
  generalize hcard : G.edgeFinset.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hbot : G = ⊥
    · subst G
      refine ⟨∅, by simp, ?_, by simp⟩
      simp [IsDecomposition]
    obtain ⟨v, p, hp⟩ := exists_cycle_of_even_degree_of_ne_bot heven hbot
    let C := p.toSubgraph.spanningCoe
    let R := G \ C
    have hCG : C ≤ G := p.toSubgraph.spanningCoe_le
    have hCeven : ∀ x, Even (C.degree x) := hp.even_degree_spanningCoe_toSubgraph
    have hReven : ∀ x, Even (R.degree x) := even_degree_sdiff_of_even hCG heven hCeven
    have hCcard : C.edgeFinset.card = p.length :=
      hp.isTrail.spanningCoe_toSubgraph_edgeFinset_card
    have hsum : R.edgeFinset.card + p.length = n := by
      rw [← hcard, ← hCcard]
      change (G \ C).edgeFinset.card + C.edgeFinset.card = G.edgeFinset.card
      rw [edgeFinset_sdiff]
      exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hCG)
    have hplen : 3 ≤ p.length := hp.three_le_length
    have hRlt : R.edgeFinset.card < n := by omega
    obtain ⟨D, hDcycle, hDdec, hDcard⟩ := ih R.edgeFinset.card hRlt R
      (by simpa only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] using hReven)
      (by simp only [edgeFinset_card, ← Nat.card_eq_fintype_card])
    refine ⟨insert p.toSubgraph (promoteDecomposition sdiff_le D), ?_,
      hDdec.insert_sdiff, ?_⟩
    · intro H hH
      rcases Finset.mem_insert.mp hH with rfl | hH
      · exact hp.connected_regular_coe_toSubgraph
      · obtain ⟨K, hK, rfl⟩ := (mem_promoteDecomposition sdiff_le D H).mp hH
        constructor
        · exact (hDcycle K hK).1
        · intro u
          have hku := (hDcycle K hK).2 ⟨u.val, u.property⟩
          rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard] at hku ⊢
          simpa only [Subgraph.neighborSet, Subgraph.promote] using hku
    · have hle : (insert p.toSubgraph (promoteDecomposition sdiff_le D)).card ≤ D.card + 1 := by
        simpa using Finset.card_insert_le p.toSubgraph (promoteDecomposition sdiff_le D)
      omega

end SimpleGraph
