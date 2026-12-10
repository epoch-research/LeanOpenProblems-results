import Submission.ExtendEven

/-! # Minimum cost of a cycle-and-edge partition -/

namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Every finite graph has a partition of cost at most its number of edges. -/
lemma exists_cost_witness_edges (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ S ∈ D, Good S.coe) ∧ IsDecomposition G D ∧
      D.card ≤ G.edgeFinset.card := by
  classical
  obtain ⟨D, hg, hd, hc⟩ := Erdos184Prep.complete_packing (G := G) ∅ (by simp)
  refine ⟨D, ?_, hd, ?_⟩
  · intro S h
    obtain hs | hs := hg S h
    · simp at hs
    · right; convert! hs
  · simpa [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using hc

private lemma exists_cost_witness (G : SimpleGraph V) :
    ∃ n : ℕ, ∃ D : Finset G.Subgraph, (∀ S ∈ D, Good S.coe) ∧ IsDecomposition G D ∧ D.card = n := by
  obtain ⟨D, hg, hd, _⟩ := exists_cost_witness_edges G
  exact ⟨_, D, hg, hd, rfl⟩

/-- Least number of pieces in an edge-disjoint partition of `G` into simple cycles and edges. -/
noncomputable def cost (G : SimpleGraph V) : ℕ := Nat.find (exists_cost_witness G)

lemma cost_spec (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ S ∈ D, Good S.coe) ∧ IsDecomposition G D ∧ D.card = cost G :=
  Nat.find_spec (exists_cost_witness G)

lemma cost_le_of_decomp {G : SimpleGraph V} (D : Finset G.Subgraph) (hg : ∀ S ∈ D, Good S.coe)
    (hd : IsDecomposition G D) : cost G ≤ D.card :=
  Nat.find_min' (exists_cost_witness G) ⟨D, hg, hd, rfl⟩

lemma cost_le_card_edges (G : SimpleGraph V) : cost G ≤ G.edgeFinset.card := by
  obtain ⟨D, hg, hd, hc⟩ := exists_cost_witness_edges G
  exact (cost_le_of_decomp D hg hd).trans hc

@[simp] lemma cost_bot : cost (⊥ : SimpleGraph V) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact cost_le_of_decomp ∅ (by simp) ⟨by simp, by simp⟩

/-- Interpret a partition of a smaller graph as a packing in a larger graph. -/
private lemma cost_push_partition {K G : SimpleGraph V} (hle : K ≤ G) (D : Finset K.Subgraph)
    (hg : ∀ S ∈ D, Good S.coe) (hd : IsDecomposition K D) :
    ∃ E : Finset G.Subgraph, (∀ S ∈ E, Good S.coe) ∧
      Set.PairwiseDisjoint (E : Set G.Subgraph) (fun S ↦ S.edgeSet) ∧
      (⋃ S ∈ E, S.edgeSet) = K.edgeSet ∧ E.card ≤ D.card := by
  classical
  let f := pushSub hle
  refine ⟨D.image f, ?_, ?_, ?_, Finset.card_image_le⟩
  · intro S hS
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hS
    exact hg A hA
  · intro S hS T hT hn
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hT
    exact hd.1 hA hB (fun h ↦ hn (congrArg f h))
  · ext e
    rw [← hd.2]
    constructor
    · intro he
      obtain ⟨S, hS, h⟩ := Set.mem_iUnion₂.1 he
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.1 hS
      exact Set.mem_iUnion₂.2 ⟨A,hA,h⟩
    · intro he
      obtain ⟨A,hA,h⟩ := Set.mem_iUnion₂.1 he
      exact Set.mem_iUnion₂.2 ⟨f A, Finset.mem_image_of_mem _ hA, h⟩

/-- On an edge-disjoint union, concatenate two optimum partitions. -/
lemma cost_sup {K L : SimpleGraph V} (hd : Disjoint K L) : cost (K ⊔ L) ≤ cost K + cost L := by
  classical
  obtain ⟨D, hgD, hdD, hD⟩ := cost_spec K
  obtain ⟨E, hgE, hdE, hE⟩ := cost_spec L
  obtain ⟨D', hgD', hdD', huD', hD'⟩ := cost_push_partition (G := K ⊔ L) le_sup_left D hgD hdD
  obtain ⟨E', hgE', hdE', huE', hE'⟩ := cost_push_partition (G := K ⊔ L) le_sup_right E hgE hdE
  have hx {A B : (K ⊔ L).Subgraph} (hA : A ∈ D') (hB : B ∈ E') : Disjoint A.edgeSet B.edgeSet := by
    apply (SimpleGraph.disjoint_edgeSet.mpr hd).mono
    · rw [← huD']; exact fun e he ↦ Set.mem_iUnion₂.mpr ⟨A,hA,he⟩
    · rw [← huE']; exact fun e he ↦ Set.mem_iUnion₂.mpr ⟨B,hB,he⟩
  refine (cost_le_of_decomp (D' ∪ E') ?_ ?_).trans ?_
  · intro S hS
    exact (Finset.mem_union.mp hS).elim (hgD' S) (hgE' S)
  · refine ⟨?_, ?_⟩
    · intro A hA B hB hn
      change A ∈ D' ∪ E' at hA
      change B ∈ D' ∪ E' at hB
      rcases Finset.mem_union.1 hA with hA | hA <;> rcases Finset.mem_union.1 hB with hB | hB
      · exact hdD' hA hB hn
      · exact hx hA hB
      · exact (hx hB hA).symm
      · exact hdE' hA hB hn
    · ext e
      rw [SimpleGraph.edgeSet_sup, ← huD', ← huE']
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_union, Set.mem_union]
      grind
  · exact (Finset.card_union_le ..).trans (hD ▸ hE ▸ Nat.add_le_add hD' hE')

lemma cost_split {K G : SimpleGraph V} (hle : K ≤ G) : cost G ≤ cost K + cost (G \ K) := by
  have h := cost_sup (K := K) (L := G \ K) disjoint_sdiff_self_right
  rwa [sup_sdiff_cancel_right hle] at h

lemma cost_spanningCoe_le_one {G : SimpleGraph V} (H : G.Subgraph) (hH : Good H.coe) :
    cost H.spanningCoe ≤ 1 := by
  classical
  let H' : H.spanningCoe.Subgraph :=
    { verts := H.verts, Adj := H.Adj, adj_sub := id, edge_vert := H.edge_vert, symm := H.symm }
  have he : H'.edgeSet = H.spanningCoe.edgeSet := rfl
  have h : cost H.spanningCoe ≤ ({H'} : Finset H.spanningCoe.Subgraph).card := by
    apply cost_le_of_decomp
    · simpa using (show Good H'.coe from hH)
    · exact ⟨by simp, by simpa using he⟩
  simpa using h

lemma cost_cycle_le_one {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    cost c.toSubgraph.spanningCoe ≤ 1 := by
  apply cost_spanningCoe_le_one _ ∘ Or.inl
  convert! Erdos184Prep.walk_cycle_good hc

end Erdos184Aux
