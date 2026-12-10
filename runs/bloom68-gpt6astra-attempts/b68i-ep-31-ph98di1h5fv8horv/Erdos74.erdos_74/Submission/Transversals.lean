import FormalConjecturesUtil
import Submission.Hitting

/-!
# Transversals for bounded-length odd closed walks

If every subgraph on at most twice `Erdos74Hitting.bound L k` vertices can be
made bipartite by deleting at most `k` edges, then a single finite set of at
most `k` edges meets every odd closed walk of length at most `L` in the whole
graph. Neither the ambient vertex type nor the graph is assumed finite.

This file is independent of `Submission.Spec`.
-/

namespace Erdos74Transversals

open SimpleGraph

universe u

variable {V : Type u}

/-- The subgraph consisting of the edges of `G` in `U`, with all endpoints of
`U` as vertices. Pairs in `U` that are not edges of `G` cause no difficulty. -/
private noncomputable def edgeSubgraph (G : SimpleGraph V)
    (U : Finset (Sym2 V)) : G.Subgraph := by
  classical
  exact
    { verts := (U.biUnion Sym2.toFinset : Set V)
      Adj := fun a b => G.Adj a b ∧ s(a, b) ∈ U
      adj_sub := fun h => h.1
      edge_vert := by
        intro a b h
        exact Finset.mem_biUnion.mpr ⟨s(a, b), h.2, by simp⟩
      symm := ⟨fun a b h => ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩ }

private lemma edgeSubgraph_verts_finite (G : SimpleGraph V) (U : Finset (Sym2 V)) :
    (edgeSubgraph G U).verts.Finite := by
  classical
  exact (U.biUnion Sym2.toFinset).finite_toSet

private lemma edgeSubgraph_verts_ncard_le (G : SimpleGraph V) (U : Finset (Sym2 V)) :
    (edgeSubgraph G U).verts.ncard ≤ 2 * U.card := by
  classical
  change (U.biUnion Sym2.toFinset : Set V).ncard ≤ 2 * U.card
  rw [Set.ncard_coe_finset]
  calc
    (U.biUnion Sym2.toFinset).card ≤ U.card * 2 := by
      apply Finset.card_biUnion_le_card_mul
      intro e he
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    _ = 2 * U.card := Nat.mul_comm _ _

private lemma edgeSubgraph_edgeSet_subset (G : SimpleGraph V) (U : Finset (Sym2 V)) :
    (edgeSubgraph G U).edgeSet ⊆ (U : Set (Sym2 V)) := by
  intro e he
  induction e using Sym2.ind with
  | h a b => exact he.2

/-- A closed walk whose edges lie in a bipartite subgraph cannot have odd length.
The nonempty-walk case uses the walk's own subgraph, so no additional vertex
is needed for the finite certificate. -/
private lemma not_odd_of_edges_subset (G : SimpleGraph V) (A : G.Subgraph)
    (hA : A.coe.IsBipartite) {v : V} (w : G.Walk v v)
    (hw : ∀ e, e ∈ w.edges → e ∈ A.edgeSet) : ¬ Odd w.length := by
  intro hodd
  have hnil : ¬ w.Nil := by
    intro hn
    simp only [hn.length_eq_zero, Nat.not_odd_zero] at hodd
  have hle : w.toSubgraph ≤ A := (w.toSubgraph_le_iff hnil).mpr hw
  have htwo : w.toSubgraph.coe.IsBipartite :=
    Colorable.of_hom (Subgraph.inclusion hle) hA
  have heven := two_colorable_iff_forall_loop_even.mp htwo _ w.mapToSubgraph
  have hlen : w.mapToSubgraph.length = w.length := by
    have h := congrArg Walk.length w.map_mapToSubgraph_hom
    simpa only [Walk.length_map] using! h
  rw [hlen] at heven
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- Local bipartizations on at most `2 * Erdos74Hitting.bound L k` vertices
produce a global set of at most `k` edges whose deletion eliminates every odd
closed walk of length at most `L`. -/
theorem exists_transversal_of_local (G : SimpleGraph V) (L k : ℕ)
    (hlocal : ∀ A : G.Subgraph, A.verts.Finite →
      A.verts.ncard ≤ 2 * Erdos74Hitting.bound L k →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.ncard ≤ k ∧
        (A.deleteEdges E).coe.IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ (v : V) (w : (G.deleteEdges (E : Set (Sym2 V))).Walk v v),
        w.length ≤ L → ¬ Odd w.length := by
  classical
  let ℱ : Set (Finset (Sym2 V)) :=
    {F | ∃ (v : V) (w : G.Walk v v),
      Odd w.length ∧ w.length ≤ L ∧ F = w.edges.toFinset}
  have hrank : ∀ F ∈ ℱ, F.card ≤ L := by
    rintro F ⟨v, w, hodd, hw, rfl⟩
    calc
      w.edges.toFinset.card ≤ w.edges.length := List.toFinset_card_le _
      _ = w.length := w.length_edges
      _ ≤ L := hw
  have hcert : ∀ U : Finset (Sym2 V), U.card ≤ Erdos74Hitting.bound L k →
      ∃ D : Finset (Sym2 V), D.card ≤ k ∧
        ∀ F ∈ ℱ, F ⊆ U → (F ∩ D).Nonempty := by
    intro U hU
    let A := edgeSubgraph G U
    obtain ⟨E, hEA, hEcard, hEbip⟩ := hlocal A
      (edgeSubgraph_verts_finite G U)
      ((edgeSubgraph_verts_ncard_le G U).trans (Nat.mul_le_mul_left 2 hU))
    have hEfinite : E.Finite :=
      U.finite_toSet.subset (hEA.trans (edgeSubgraph_edgeSet_subset G U))
    refine ⟨hEfinite.toFinset, ?_, ?_⟩
    · rw [← Set.ncard_eq_toFinset_card E hEfinite]
      exact hEcard
    · rintro F ⟨v, w, hodd, hw, rfl⟩ hFU
      by_contra hhit
      have havoid : ∀ e, e ∈ w.edges → e ∉ E := by
        intro e he heE
        apply hhit
        exact ⟨e, Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr he, hEfinite.mem_toFinset.mpr heE⟩⟩
      apply (not_odd_of_edges_subset G (A.deleteEdges E) hEbip w ?_) hodd
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        change (G.Adj a b ∧ s(a, b) ∈ U) ∧ s(a, b) ∉ E
        exact ⟨⟨w.adj_of_mem_edges he, hFU (List.mem_toFinset.mpr he)⟩, havoid _ he⟩
  obtain ⟨E, hEcard, hhit⟩ := Erdos74Hitting.exists_transversal_of_local hrank hcert
  refine ⟨E, hEcard, ?_⟩
  intro v w hw hodd
  let q : G.Walk v v := w.mapLe (G.deleteEdges_le (E : Set (Sym2 V)))
  have hq : q.edges.toFinset ∈ ℱ := by
    refine ⟨v, q, ?_, ?_, rfl⟩
    · simpa only [q, Walk.length_mapLe] using hodd
    · simpa only [q, Walk.length_mapLe] using hw
  obtain ⟨e, he⟩ := hhit q.edges.toFinset hq
  obtain ⟨heq, heE⟩ := Finset.mem_inter.mp he
  have hew : e ∈ w.edges := by
    simpa only [q, Walk.edges_mapLe_eq_edges, List.mem_toFinset] using heq
  have hdeleted := w.edges_subset_edgeSet hew
  rw [SimpleGraph.edgeSet_deleteEdges] at hdeleted
  exact hdeleted.2 heE

end Erdos74Transversals
