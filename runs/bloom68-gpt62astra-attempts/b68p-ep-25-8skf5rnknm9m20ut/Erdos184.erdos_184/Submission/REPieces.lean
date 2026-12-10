import Submission.Interfaces

/-! Realizing individual pieces of a labeled edge set in the original graph. -/
namespace EG184.RE

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Consecutive entries of a list are joined by edges of `pe`. -/
private lemma chain_pe (p : List ℕ) : p.IsChain (fun a b => s(a,b) ∈ pe p) := by
  induction p using List.twoStepInduction with
  | nil => exact .nil
  | singleton a => exact .singleton a
  | cons_cons a b t _ ih =>
    have he : pe (a :: b :: t) = insert s(a,b) (pe (b :: t)) := by simp [pe]
    rw [he]
    exact .cons_cons (Finset.mem_insert_self ..)
      ((ih b).imp (fun _ _ h => Finset.mem_insert_of_mem h))

/-- A chain with at least one edge in the labeled graph uses only genuine vertex labels.
Lift its list to `V`, without needing a default vertex when `V` is empty. -/
private lemma lift_chain (f : V ↪ ℕ) {p : List ℕ} (hp : p.IsChain (G.map f).Adj)
    (hl : 2 ≤ p.length) : ∃ q : List V, q.map f = p := by
  induction p using List.twoStepInduction with
  | nil | singleton => simp at hl
  | cons_cons a b t _ ih =>
    obtain ⟨u, v, _, hu, hv⟩ := (SimpleGraph.map_adj f G a b).mp hp.rel
    cases t with
    | nil => exact ⟨[u, v], by simp [hu, hv]⟩
    | cons c t =>
      obtain ⟨q, hq⟩ := ih b hp.of_cons (by simp)
      exact ⟨u :: q, by simp [hu, hq]⟩

/-- Close a list of distinct vertices along its last edge. Its walk is a cycle:
after the first step the support is a cyclic shift of the original list. -/
private lemma cycle_walk {q : List V} (hn : q.Nodup) (hl : 3 ≤ q.length)
    (hc : (q ++ q.take 1).IsChain G.Adj) :
    ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.support = q ++ q.take 1 := by
  cases q with
  | nil => simp at hl
  | cons a t =>
    let l := (a :: t) ++ [a]
    have hc' : l.IsChain G.Adj := by simpa [l] using hc
    let w : G.Walk a a := (Walk.ofSupport l (by simp [l]) hc').copy rfl List.getLast_concat
    have hs : w.support = l :=
      (Walk.support_copy _ rfl List.getLast_concat).trans (Walk.support_ofSupport _ hc')
    have hlen := w.length_support
    rw [hs] at hlen
    simp only [l, List.length_append, List.length_cons, List.length_nil] at hlen hl
    have hw : 3 ≤ w.length := by omega
    have hpath : w.tail.IsPath := by
      rw [Walk.isPath_def, w.support_tail_of_not_nil (Walk.length_eq_zero_iff.not.mp (by omega)), hs]
      change (t ++ [a]).Nodup
      rw [List.nodup_append_comm]
      exact hn
    exact ⟨a, w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, hw⟩,
      by simpa [l] using hs⟩

/-- The labeled edges of the walk subgraph are exactly the consecutive pairs of labels. -/
private lemma labeled_walk_edges (f : V ↪ ℕ) {a b : V} (w : G.Walk a b) :
    f.sym2Map '' w.toSubgraph.edgeSet = (pe (w.support.map f) : Set (Sym2 ℕ)) := by
  let m := (SimpleGraph.Embedding.map f G).toHom
  calc
    _ = (w.map m).edgeSet := by rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_map]; rfl
    _ = _ := by
      ext e
      simp only [Walk.mem_edgeSet, Walk.edges_eq_zipWith_support, Walk.support_map,
        Finset.mem_coe, pe, List.mem_toFinset]
      rfl

variable [Fintype V]

open scoped Classical in
/-- A list cycle in the labeled edge set gives a connected 2-regular subgraph of `G`. -/
lemma cyclePiece (f : V ↪ ℕ) {p : List ℕ} (hn : p.Nodup) (hl : 3 ≤ p.length)
    (hE : (ce p : Set (Sym2 ℕ)) ⊆ (G.map f).edgeSet) :
    ∃ H : G.Subgraph, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      f.sym2Map '' H.edgeSet = (ce p : Set (Sym2 ℕ)) := by
  have hc : (p ++ p.take 1).IsChain (G.map f).Adj :=
    (chain_pe _).imp fun _ _ h => hE h
  obtain ⟨q, hq⟩ := lift_chain f hc.left_of_append (by omega)
  have hclosed : (q ++ q.take 1).map f = p ++ p.take 1 := by simp [hq]
  have hchain : (q ++ q.take 1).IsChain G.Adj :=
    List.isChain_of_isChain_map f (fun _ _ => SimpleGraph.map_adj_apply.mp) (hclosed ▸ hc)
  obtain ⟨a, w, hw, hs⟩ := cycle_walk ((hq ▸ hn : (q.map f).Nodup).of_map f)
    (by simpa [← hq] using hl) hchain
  refine ⟨w.toSubgraph, ⟨w.toSubgraph_connected.coe, ?_⟩, ?_⟩
  · intro v
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp v.property)
  · rw [labeled_walk_edges, hs, hclosed, ce]

open scoped Classical in
private lemma card_coe_edges (H : G.Subgraph) : H.coe.edgeFinset.card = H.edgeSet.ncard := by
  calc
    _ = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = (Sym2.map (Subtype.val : H.verts → V) '' H.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = _ := congrArg Set.ncard H.image_coe_edgeSet_coe

open scoped Classical in
/-- A single labeled edge lifts to its edge subgraph in `G`. -/
lemma edgePiece (f : V ↪ ℕ) {e : Sym2 ℕ} (he : e ∈ (G.map f).edgeSet) :
    ∃ H : G.Subgraph, H.coe.edgeFinset.card = 1 ∧ f.sym2Map '' H.edgeSet = {e} := by
  rw [SimpleGraph.edgeSet_map] at he
  obtain ⟨z, hz, rfl⟩ := he
  induction z using Sym2.ind with
  | h u v =>
    exact ⟨G.subgraphOfAdj (show G.Adj u v from hz), by simp [card_coe_edges], by simp⟩

end EG184.RE
