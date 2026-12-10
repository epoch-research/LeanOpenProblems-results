import Submission.EvenCore
import FormalConjecturesUtil

/-! Qualitative cycle decomposition in native `SimpleGraph`, keeping every part in
a fixed ambient graph.  The quantitative bound here is on edges, not vertices. -/
namespace E184Research
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

def WalkPiece {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.toSubgraph = H

/-- Pairwise disjoint parts cover precisely the edges of `K`. -/
def PartsAt (K G : SimpleGraph V) (A : Finset G.Subgraph) : Prop :=
  (A : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧ (⋃ H ∈ A, H.edgeSet) = K.edgeSet

omit [Fintype V] in
lemma PartsAt.subset {K G : SimpleGraph V} {A : Finset G.Subgraph} (ha : PartsAt K G A)
    {T : G.Subgraph} (hT : T ∈ A) : T.edgeSet ⊆ K.edgeSet := by
  rw [← ha.2]; exact Set.subset_biUnion_of_mem (s := (A : Set G.Subgraph)) (u := Subgraph.edgeSet) hT

theorem even_sdiff {K C : SimpleGraph V} (h : C ≤ K) (he : EvenDegrees K) (hc : EvenDegrees C) :
    EvenDegrees (K \ C) := by
  intro v
  rw [neighborSet_sdiff, Set.ncard_sdiff (neighborSet_mono h v)]
  exact (Nat.even_sub (Set.ncard_le_ncard (neighborSet_mono h v))).mpr ⟨fun _ ↦ hc v, fun _ ↦ he v⟩

theorem even_forest_empty {K : SimpleGraph V} (h : EvenDegrees K) (ha : K.IsAcyclic) : K = ⊥ := by
  classical
  by_contra hn
  obtain ⟨u, v, huv⟩ := K.ne_bot_iff_exists_adj.mp hn
  have : Nonempty K.support := ⟨⟨u, huv.mem_support_left⟩⟩
  let J := K.induce K.support
  have hs := forest_size (ha.induce K.support)
  have htwo (v : K.support) : 2 ≤ J.degree v := by
    change 2 ≤ (K.induce K.support).degree v
    rw [degree_induce_support]
    have hv := (K.degree_pos_iff_mem_support v.val).mpr v.2
    have hh : Even (K.degree v.val) := by
      simpa only [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using h v.val
    obtain ⟨b, hb⟩ := hh; omega
  have hc : 2 * Fintype.card K.support ≤ 2 * J.edgeFinset.card := calc
    _ = ∑ _ : K.support, 2 := by simp [mul_comm]
    _ ≤ ∑ v : K.support, J.degree v := Finset.sum_le_sum (fun v _ ↦ htwo v)
    _ = _ := J.sum_degrees_eq_twice_card_edges
  have hpos : 0 < Fintype.card K.support := Fintype.card_pos
  change J.edgeFinset.card ≤ Fintype.card K.support - 1 at hs
  omega

omit [Fintype V] in
/-- Add a new piece to a disjoint partition when its complement was already covered. -/
lemma insert_piece {G K : SimpleGraph V} (H : G.Subgraph) (hc : H.spanningCoe ≤ K)
    {D : Finset G.Subgraph} (hd : PartsAt (K \ H.spanningCoe) G D) : PartsAt K G (insert H D) := by
  classical
  have hcompat (T : G.Subgraph) (hT : T ∈ D) : Disjoint H.edgeSet T.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he heT
    have hr := hd.subset hT heT
    rw [edgeSet_sdiff, Subgraph.edgeSet_spanningCoe] at hr
    exact hr.2 he
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_insert]; exact hd.1.insert fun T hT _ ↦ hcompat T hT
  · have hC : H.edgeSet ⊆ K.edgeSet := by simpa using edgeSet_mono hc
    rw [Finset.set_biUnion_insert, hd.2, edgeSet_sdiff, Subgraph.edgeSet_spanningCoe]
    exact Set.union_sdiff_cancel hC

/-- Any even subgraph `K` can be partitioned into simple cycles of `G`, with the trivial
`3 * #cycles ≤ #edges(K)` count. This result is not the Erdős–Gallai conjecture. -/
theorem cycle_partition {G : SimpleGraph V} (K : SimpleGraph V) : K ≤ G → EvenDegrees K →
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, WalkPiece H) ∧ PartsAt K G D ∧ 3 * D.card ≤ K.edgeSet.ncard := by
  classical
  induction K using WellFoundedLT.induction
  rename_i K ih
  intro hKG he
  by_cases hzero : K = ⊥
  · subst K; exact ⟨∅, by simp, by simp [PartsAt], by simp⟩
  have hn : ¬ K.IsAcyclic := fun h ↦ hzero (even_forest_empty he h)
  change ¬ (∀ ⦃u : V⦄ (p : K.Walk u u), ¬ p.IsCycle) at hn
  push Not at hn
  obtain ⟨u,p,hp⟩ := hn
  let q := p.mapLe hKG
  let H := q.toSubgraph
  let C := H.spanningCoe
  have hsets : C.edgeSet = p.edgeSet := by
    rw [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph, Walk.edgeSet_mapLe_eq_edgeSet]
  have hC : C ≤ K := by
    apply edgeSet_subset_edgeSet.mp
    rw [hsets]; exact p.edges_subset_edgeSet
  have hq : q.IsCycle := hp.mapLe hKG
  have h3 : 3 ≤ C.edgeSet.ncard := by
    rw [hsets, show p.edgeSet = ↑p.edges.toFinset from (List.coe_toFinset _).symm,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
    exact hp.isCircuit.three_le_length
  have hlt : K \ C < K := by
    apply lt_of_le_of_ne sdiff_le
    intro hk
    have hd : Disjoint C K := hk ▸ (disjoint_sdiff_self_right : Disjoint C (K \ C))
    have hc0 : C = ⊥ := le_bot_iff.mp ((le_inf le_rfl hC).trans hd.le_bot)
    simp [hc0] at h3
  obtain ⟨D, hD, hd, hnum⟩ := ih (K \ C) hlt (sdiff_le.trans hKG) (even_sdiff hC he (even_cycle q hq))
  refine ⟨insert H D, ?_, insert_piece H hC hd, ?_⟩
  · intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact ⟨u, q, hq, rfl⟩
    · exact hD T hT
  · rw [edgeSet_sdiff, Set.ncard_sdiff (edgeSet_mono hC)] at hnum
    have hcnum := Set.ncard_le_ncard (edgeSet_mono hC)
    have hb := Finset.card_insert_le H D
    omega

end E184Research
