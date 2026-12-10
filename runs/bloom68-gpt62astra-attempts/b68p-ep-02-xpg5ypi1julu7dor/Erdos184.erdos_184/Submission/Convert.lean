import Submission.Core

/-!
# From `Pay` certificates to graph decompositions

Label the vertices by an embedding into `ℕ`, but build the pieces as subgraphs of the
original graph. In particular, an edge in a certificate gives an adjacency only after
we know that the certified edge set is contained in the relabeled graph.
-/

namespace EG
open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- Lift an open list of links with specified endpoints. The walk remembers both the
ordered vertices and the unordered edges, even before imposing any simplicity condition. -/
private theorem liftLinks (f : V ↪ ℕ) (t : List ℕ) (u v : V)
    (h : ∀ e ∈ links ((f u :: t) ++ [f v]), e ∈ (G.map f).edgeSet) :
    ∃ p : G.Walk u v, p.support.map f = (f u :: t) ++ [f v] ∧
      p.edges.map f.sym2Map = links ((f u :: t) ++ [f v]) := by
  induction t generalizing u with
  | nil =>
    have ha : (G.map f).Adj (f u) (f v) := (G.map f).mem_edgeSet.mp (h _ (.head _))
    have huv : G.Adj u v := map_adj_apply.mp ha
    exact ⟨huv.toWalk, rfl, rfl⟩
  | cons a t ih =>
    have ha : (G.map f).Adj (f u) a := (G.map f).mem_edgeSet.mp (h _ (.head _))
    obtain ⟨u', w, huw, hu, rfl⟩ := (map_adj f G _ _).mp ha
    obtain rfl : u' = u := f.injective hu
    obtain ⟨p, hs, he⟩ := ih w (fun e hm ↦ h e (.tail _ hm))
    exact ⟨.cons huw p, congrArg (List.cons _) hs, congrArg (List.cons _) he⟩

/-- The closing copy of the start vertex is the only repetition: the tail is a path
and the bound on the length rules out the two-step backtrack. -/
private theorem liftCycle (f : V ↪ ℕ) (x : ℕ) (t : List ℕ) (hn : (x :: t).Nodup)
    (hl : 2 ≤ t.length)
    (hsub : ((links ((x :: t) ++ [x])).toFinset : Set (Sym2 ℕ)) ⊆ (G.map f).edgeSet) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧
      p.edges.map f.sym2Map = links ((x :: t) ++ [x]) := by
  have hx : ∃ u, f u = x := by
    cases t with
    | nil => simp at hl
    | cons y t =>
      have ha : (G.map f).Adj x y := (G.map f).mem_edgeSet.mp (hsub (List.mem_toFinset.mpr (.head _)))
      obtain ⟨u, _, _, hu, _⟩ := (map_adj f G _ _).mp ha
      exact ⟨u, hu⟩
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨p, hs, he⟩ := liftLinks f t u u (fun _ hm ↦ hsub (List.mem_toFinset.mpr hm))
  have len : 3 ≤ p.length := by
    have eq := congrArg List.length hs
    simp at eq
    omega
  refine ⟨u, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, len⟩, he⟩
  apply (Walk.isPath_def _).mpr
  apply List.Nodup.of_map (f : V → ℕ)
  rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), List.map_tail, hs]
  exact List.nodup_append_comm.mpr hn

/-- The finite labeled edge set has exactly the edges of the pushed-forward graph. -/
private theorem labeledEdges [Fintype V] (G : SimpleGraph V) (f : V ↪ ℕ) :
    (G.edgeFinset.map f.sym2Map : Set (Sym2 ℕ)) = (G.map f).edgeSet := by
  rw [Finset.coe_map, coe_edgeFinset, edgeSet_map]

private theorem labeledOn [Fintype V] (G : SimpleGraph V) (f : V ↪ ℕ) :
    On (G.edgeFinset.map f.sym2Map) (Finset.univ.map f) := by
  intro x y h
  have ha : (G.map f).Adj x y := (G.map f).mem_edgeSet.mp ((labeledEdges G f).subset h)
  obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj f G _ _).mp ha
  exact ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), Finset.mem_map_of_mem _ (Finset.mem_univ _),
    f.injective.ne huv.ne⟩

section Pieces
variable [Fintype V]

private abbrev Good (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

/-- Counting edges internally in a subgraph agrees with counting them on ambient vertices. -/
private theorem internalEdgeCard (H : G.Subgraph) : H.coe.edgeFinset.card = H.edgeSet.ncard := by
  calc
    H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = (Sym2.map (Subtype.val : H.verts → V) '' H.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = H.edgeSet.ncard := by rw [H.image_coe_edgeSet_coe]

private theorem edgeGood {u v : V} (h : G.Adj u v) : Good (G.subgraphOfAdj h) := by
  right
  rw [internalEdgeCard, edgeSet_subgraphOfAdj, Set.ncard_singleton]

private theorem cycleGood {u : V} (p : G.Walk u u) (hp : p.IsCycle) : Good p.toSubgraph := by
  left
  refine ⟨p.toSubgraph_connected.coe, fun v ↦ ?_⟩
  rw [p.toSubgraph.coe_degree]
  exact (Set.fintypeCard_eq_ncard _).trans
    (hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.property))

/-- A partition of just `E`, still using subgraphs of the same ambient `G`. -/
private structure Parts (f : V ↪ ℕ) (E : Edges) (D : Finset G.Subgraph) : Prop where
  good : ∀ H ∈ D, Good H
  disj : (D : Set G.Subgraph).PairwiseDisjoint (fun H ↦ H.edgeSet)
  cover : ∀ e : Sym2 V, (∃ H ∈ D, e ∈ H.edgeSet) ↔ f.sym2Map e ∈ E

private theorem singletonParts {f : V ↪ ℕ} {E : Edges} {H : G.Subgraph} (hg : Good H)
    (hm : ∀ e : Sym2 V, e ∈ H.edgeSet ↔ f.sym2Map e ∈ E) : Parts f E {H} := by
  refine ⟨by simpa using hg, ?_, fun e ↦ by simpa using hm e⟩
  simpa only [Finset.coe_singleton] using Set.pairwiseDisjoint_singleton H (fun K ↦ K.edgeSet)

private theorem unionParts {f : V ↪ ℕ} {A B : Edges} {D T : Finset G.Subgraph}
    (hd : Disjoint A B) (pa : Parts f A D) (pb : Parts f B T) : Parts f (A ∪ B) (D ∪ T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    exact (Finset.mem_union.mp hH).elim (pa.good H) (pb.good H)
  · rw [Finset.coe_union]
    apply pa.disj.union pb.disj
    intro H hH K hK _
    apply Set.disjoint_left.mpr
    intro e heH heK
    exact Finset.disjoint_left.mp hd ((pa.cover e).mp ⟨H, hH, heH⟩) ((pb.cover e).mp ⟨K, hK, heK⟩)
  · intro e
    simp only [Finset.mem_union, or_and_right, exists_or, pa.cover, pb.cover]

private theorem partsOfPay (f : V ↪ ℕ) {E : Edges} {k : ℕ} (hp : Pay E k)
    (hsub : (E : Set (Sym2 ℕ)) ⊆ (G.map f).edgeSet) :
    ∃ D : Finset G.Subgraph, Parts f E D ∧ D.card ≤ k := by
  induction hp with
  | empty => exact ⟨∅, ⟨by simp, by simp, by simp⟩, by simp⟩
  | edge x y _ =>
    have ha : (G.map f).Adj x y := (G.map f).mem_edgeSet.mp (hsub (Finset.mem_singleton_self _))
    obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj f G _ _).mp ha
    refine ⟨{G.subgraphOfAdj huv}, singletonParts (edgeGood huv) ?_, by simp⟩
    intro e
    rw [edgeSet_subgraphOfAdj, Set.mem_singleton_iff, Finset.mem_singleton]
    exact f.sym2Map.injective.eq_iff.symm
  | cycle x t hn hl =>
    obtain ⟨u, p, hp, he⟩ := liftCycle f x t hn hl hsub
    refine ⟨{p.toSubgraph}, singletonParts (cycleGood p hp) ?_, by simp⟩
    intro e
    rw [p.edgeSet_toSubgraph, Walk.mem_edgeSet, List.mem_toFinset, ← he]
    exact (List.mem_map_of_injective f.sym2Map.injective).symm
  | add hd _ _ iha ihb =>
    obtain ⟨D, pd, hk⟩ := iha (fun _ he ↦ hsub (Finset.mem_union_left _ he))
    obtain ⟨T, pt, hl⟩ := ihb (fun _ he ↦ hsub (Finset.mem_union_right _ he))
    exact ⟨D ∪ T, unionParts hd pd pt, (Finset.card_union_le _ _).trans (Nat.add_le_add hk hl)⟩
  | weaken _ hle ih =>
    obtain ⟨D, pd, hk⟩ := ih hsub
    exact ⟨D, pd, hk.trans hle⟩

end Pieces

/-- A uniform linear `Pay` bound on nat-labeled graphs gives the same linear bound on
cycle/edge decompositions of finite graphs in any universe. -/
theorem decomposition_of_pay {C : ℕ}
    (hpay : ∀ (V : Finset ℕ) (E : Edges), On E V → Pay E (C * V.card))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ C * Fintype.card V := by
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  have hp := hpay _ _ (labeledOn G f)
  obtain ⟨D, pd, hk⟩ := partsOfPay f hp (labeledEdges G f).subset
  refine ⟨D, pd.good, ⟨pd.disj, ?_⟩, ?_⟩
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    exact (pd.cover e).trans ((Finset.mem_map' _).trans mem_edgeFinset)
  · simpa only [Finset.card_map, Finset.card_univ] using hk

end EG
