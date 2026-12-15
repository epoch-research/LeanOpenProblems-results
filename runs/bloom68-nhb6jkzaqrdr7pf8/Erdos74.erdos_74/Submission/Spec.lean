import FormalConjecturesUtil
import Submission.SphereCut

/-!
# Erdős Problem 74

*Reference:* [erdosproblems.com/74](https://www.erdosproblems.com/74)
-/

open Filter SimpleGraph

open scoped Topology Real

namespace Erdos74

open Erdos74

universe u
variable {V : Type u}

/--
For a given subgraph `A`, this is the set of all numbers `k` such that `A` can be made
bipartite by deleting `k` edges.
-/
def SimpleGraph.edgeDistancesToBipartite {G : SimpleGraph V} (A : G.Subgraph) : Set ℕ :=
  { (E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet) (_ : IsBipartite (A.deleteEdges E).coe)}

/--
The minimum number of edges that must be deleted from a subgraph `A` to make it bipartite.
-/
noncomputable def SimpleGraph.minEdgeDistToBipartite {G : SimpleGraph V} (A : G.Subgraph) : ℕ :=
  sInf <| SimpleGraph.edgeDistancesToBipartite A

/--
For a graph `G` and a number `n`, this is the set of `minEdgeDistToBipartite A` for all
induced subgraphs `A` of `G` on `n` vertices.
-/
def SimpleGraph.subgraphEdgeDistsToBipartite (G : SimpleGraph V) (n : ℕ) : Set ℕ :=
  { (SimpleGraph.minEdgeDistToBipartite A) |
    (A : Subgraph G) (_ : A.verts.ncard = n) (_ : A.verts.Finite) }

/--
For a given graph $G$ and size $n$, this defines the smallest number $k$
such that any subgraph of $G$ on $n$ vertices can be made bipartite by deleting
at most $k$ edges.

This value is optimal because it is the maximum of `minEdgeDistToBipartite` taken
over all $n$-vertex subgraphs. This means there exists at least one $n$-vertex
subgraph that requires exactly this many edge deletions.
This is Definition 3.1 in [EHS82].

[EHS82] Erdős, P. and Hajnal, A. and Szemerédi, E.,
  *On almost bipartite large chromatic graphs* Theory and practice of combinatorics (1982), 117-123.
-/
noncomputable def SimpleGraph.maxSubgraphEdgeDistToBipartite
    (G : SimpleGraph V) (n : ℕ) : ℕ := sSup <| SimpleGraph.subgraphEdgeDistsToBipartite G n

/--
Let $f(n)\to \infty$ possibly very slowly.
Is there a graph of infinite chromatic number such that every finite subgraph on $n$
vertices can be made bipartite by deleting at most $f(n)$ edges?
-/
theorem erdos_74 : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    (∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
    ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) := by
  sorry

-- TODO(firsching): add the remaining statements/comments

/-- Growth function `f(n)` for the disproof of Erdős Problem 74. -/
def f_erdos74 (n : ℕ) : ℕ :=
  Finset.sup ((Finset.range (n + 1)).filter (fun k => g_bound k ≤ n)) id

lemma k_le_g_bound (k : ℕ) : k ≤ g_bound k := by
  unfold g_bound
  by_cases hk : k = 0
  · subst hk; simp
  · have hk_pos : 1 ≤ k := by omega
    have hlt := two_mul_lt_g_bound hk_pos
    unfold g_bound at hlt
    nlinarith

lemma tendsto_f_erdos74 : Tendsto f_erdos74 atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  refine ⟨g_bound k, fun n hn => ?_⟩
  have hk_le_n : k ≤ n := le_trans (k_le_g_bound k) hn
  have hmem : k ∈ (Finset.range (n + 1)).filter (fun m => g_bound m ≤ n) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hn⟩
  exact Finset.le_sup (f := id) hmem

lemma f_erdos74_le_of_lt {n k : ℕ} (h : n < g_bound (k + 1)) : f_erdos74 n ≤ k := by
  apply Finset.sup_le
  intro m hm
  rw [Finset.mem_filter] at hm
  have hlt : g_bound m < g_bound (k + 1) := lt_of_le_of_lt hm.2 h
  have hm_lt : m < k + 1 := g_bound_strictMono.lt_iff_lt.mp hlt
  change m ≤ k
  omega

lemma subgraph_edgeSet_finite_and_ncard_le {G : SimpleGraph V} (A : G.Subgraph)
    (hfin : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  classical
  let V_A : Finset V := hfin.toFinset
  let E_all : Finset (Sym2 V) := (V_A ×ˢ V_A).image (fun p : V × V => s(p.1, p.2))
  have hsub : A.edgeSet ⊆ (E_all : Set (Sym2 V)) := by
    intro e he
    rcases e with ⟨u, v⟩
    rw [Subgraph.mem_edgeSet] at he
    have hu : u ∈ V_A := hfin.mem_toFinset.mpr (A.edge_vert he)
    have hv : v ∈ V_A := hfin.mem_toFinset.mpr (A.edge_vert he.symm)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  have hE_fin : A.edgeSet.Finite := E_all.finite_toSet.subset hsub
  refine ⟨hE_fin, ?_⟩
  have h1 : A.edgeSet.ncard ≤ (E_all : Set (Sym2 V)).ncard :=
    Set.ncard_le_ncard hsub E_all.finite_toSet
  rw [Set.ncard_coe_finset] at h1
  have h2 : E_all.card ≤ (V_A ×ˢ V_A).card := Finset.card_image_le
  rw [Finset.card_product] at h2
  have h3 : V_A.card = A.verts.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [h3] at h2
  omega

lemma edgeDistancesToBipartite_nonempty {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.refl _, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro x y hadj
  rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj, Subgraph.mem_edgeSet] at hadj
  exact False.elim (hadj.2 hadj.1)

lemma minEdgeDistToBipartite_mem_and_le {G : SimpleGraph V} (A : G.Subgraph)
    (hfin : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A ∧
      SimpleGraph.minEdgeDistToBipartite A ≤ A.verts.ncard * A.verts.ncard := by
  have hmem := edgeDistancesToBipartite_nonempty A
  have hne : (SimpleGraph.edgeDistancesToBipartite A).Nonempty := ⟨A.edgeSet.ncard, hmem⟩
  have h_inf_mem : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem hne
  have h_inf_le : SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
    Nat.sInf_le hmem
  have h_card := (subgraph_edgeSet_finite_and_ncard_le A hfin).2
  exact ⟨h_inf_mem, le_trans h_inf_le h_card⟩

lemma bddAbove_subgraphEdgeDistsToBipartite (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n * n, ?_⟩
  rintro d ⟨A, hncard, hfin, rfl⟩
  have hle := (minEdgeDistToBipartite_mem_and_le A hfin).2
  rwa [hncard] at hle

/-- Bridge Lemma: if `G.maxSubgraphEdgeDistToBipartite n ≤ f_erdos74 n` for all `n`, then for every
finite vertex set `W : Finset V`, the induced subgraph `G.induce (W : Set V)` satisfies
`HasEdgeDistBound`. -/
lemma hasEdgeDistBound_induce {G : SimpleGraph V}
    (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f_erdos74 n)
    (W : Finset V) :
    HasEdgeDistBound (G.induce (W : Set V)) := by
  classical
  let U := {v : V // v ∈ (W : Set V)}
  let H : SimpleGraph U := G.induce (W : Set V)
  intro S k hS_lt
  let S_V : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_V_card : S_V.card = S.card := Finset.card_map _
  have hS_V_ncard : (S_V : Set V).ncard = S.card := by
    rw [Set.ncard_coe_finset, hS_V_card]
  have hS_V_fin : (S_V : Set V).Finite := S_V.finite_toSet
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S_V : Set V)
  have hA_verts : A.verts = (S_V : Set V) := Subgraph.induce_verts _ _
  have hA_fin : A.verts.Finite := by rwa [hA_verts]
  have hA_ncard : A.verts.ncard = S.card := by rwa [hA_verts]
  have hA_mem_dists : SimpleGraph.minEdgeDistToBipartite A ∈
      SimpleGraph.subgraphEdgeDistsToBipartite G S.card :=
    ⟨A, hA_ncard, hA_fin, rfl⟩
  have h_min_le_max : SimpleGraph.minEdgeDistToBipartite A ≤
      G.maxSubgraphEdgeDistToBipartite S.card :=
    le_csSup (bddAbove_subgraphEdgeDistsToBipartite G S.card) hA_mem_dists
  have h_min_le_k : SimpleGraph.minEdgeDistToBipartite A ≤ k :=
    le_trans h_min_le_max (le_trans (hG S.card) (f_erdos74_le_of_lt hS_lt))
  have h_min_mem : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    (minEdgeDistToBipartite_mem_and_le A hA_fin).1
  rcases h_min_mem with ⟨E, hE_sub, hE_bip, hE_ncard⟩
  have hE_fin : E.Finite := (subgraph_edgeSet_finite_and_ncard_le A hA_fin).1.subset hE_sub
  let F : Finset (Sym2 U) := Finset.univ.filter (fun e : Sym2 U => Sym2.map Subtype.val e ∈ E)
  have hF_card : F.card ≤ k := by
    let emb : Sym2 U ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hmap_sub : ((F.map emb : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ E := by
      intro e he
      rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
      exact (Finset.mem_filter.mp he').2
    have h1 : F.card = ((F.map emb : Finset (Sym2 V)) : Set (Sym2 V)).ncard := by
      rw [Set.ncard_coe_finset, Finset.card_map]
    have h2 : ((F.map emb : Finset (Sym2 V)) : Set (Sym2 V)).ncard ≤ E.ncard :=
      Set.ncard_le_ncard hmap_sub hE_fin
    omega
  refine ⟨F, hF_card, ?_⟩
  rcases hE_bip with ⟨c_A⟩
  have h_verts_eq : (A.deleteEdges E).verts = (S_V : Set V) := by
    rw [Subgraph.deleteEdges_verts, hA_verts]
  let c : U → Fin 2 := fun u =>
    if hu : u ∈ (S : Set U) then
      have hu_V : u.val ∈ (A.deleteEdges E).verts := by
        rw [h_verts_eq]
        exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
      c_A ⟨u.val, hu_V⟩
    else 0
  refine ⟨Coloring.mk c ?_⟩
  intro u v huv
  rw [deleteEdges_adj, onSet_adj] at huv
  rcases huv with ⟨⟨hadj_H, hu_S, hv_S⟩, he_not_F⟩
  simp only [c, hu_S, hv_S, ↓reduceDIte]
  apply c_A.valid
  rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj]
  refine ⟨?_, ?_⟩
  · rw [Subgraph.induce_adj]
    exact ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, hu_S, rfl⟩),
           Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, hv_S, rfl⟩),
           Subgraph.top_adj.mpr hadj_H⟩
  · intro he_E
    apply he_not_F
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, he_E⟩

/-- De Bruijn–Erdős Compactness Lemma: if every finite induced subgraph of `G` is `k`-colorable,
then `G` is `k`-colorable. -/
lemma colorable_of_fintype_induce {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (h_fin : ∀ (W : Finset V), (G.induce (W : Set V)).Colorable k) :
    G.Colorable k := by
  classical
  let t : V × V → Set (V → Fin k) :=
    fun p => {c : V → Fin k | G.Adj p.1 p.2 → c p.1 ≠ c p.2}
  have ht_closed : ∀ p : V × V, IsClosed (t p) := by
    intro p
    change IsClosed ((fun c : V → Fin k => (c p.1, c p.2)) ⁻¹'
      {q : Fin k × Fin k | G.Adj p.1 p.2 → q.1 ≠ q.2})
    exact (isClosed_discrete _).preimage ((continuous_apply p.1).prodMk (continuous_apply p.2))
  have ht_fin : ∀ s : Finset (V × V), (⋂ p ∈ s, t p).Nonempty := by
    intro s
    let W : Finset V := s.image Prod.fst ∪ s.image Prod.snd
    rcases h_fin W with ⟨c_W⟩
    let c : V → Fin k := fun v => if hv : v ∈ (W : Set V) then c_W ⟨v, hv⟩ else 0
    refine ⟨c, Set.mem_iInter₂.mpr ?_⟩
    intro p hp hadj
    have hp1 : p.1 ∈ (W : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    have hp2 : p.2 ∈ (W : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    simp only [c, hp1, hp2, ↓reduceDIte]
    exact c_W.valid hadj
  rcases CompactSpace.iInter_nonempty ht_closed ht_fin with ⟨c, hc⟩
  refine ⟨Coloring.mk c ?_⟩
  intro u v hadj
  exact (Set.mem_iInter.mp hc (u, v)) hadj

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h_conj
  rcases h_conj Erdos74.f_erdos74 Erdos74.tendsto_f_erdos74 with ⟨V, G, h_chrom, h_dist⟩
  have h_col8 : G.Colorable 8 := by
    apply Erdos74.colorable_of_fintype_induce
    intro W
    classical
    exact Erdos74.colorable_eight_of_hasEdgeDistBound (G.induce (W : Set V))
      (Erdos74.hasEdgeDistBound_induce h_dist W)
  have h_le8 : G.chromaticNumber ≤ (8 : ℕ∞) :=
    chromaticNumber_le_iff_colorable.mpr h_col8
  rw [h_chrom] at h_le8
  exact absurd (top_le_iff.mp h_le8) (by decide)
