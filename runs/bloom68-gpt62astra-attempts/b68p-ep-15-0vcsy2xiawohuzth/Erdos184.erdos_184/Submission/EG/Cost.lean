import Submission.EG.CostArithmetic

/-! Close client paths using their private supplies, then pay only the remaining inside
edges and the unused cut at the client set. -/

namespace Research184
open SimpleGraph
open scoped Classical

variable {V : Type*}

private lemma incident_of_mem_support {G : SimpleGraph V} {u v x : V} {p : G.Walk u v}
    (hne : u ≠ v) (hx : x ∈ p.support) : ∃ y, G.Adj x y := by
  obtain ⟨e, he, hx⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (p := p) (Walk.not_nil_of_ne hne)).mp hx
  exact ⟨Sym2.Mem.other hx, p.adj_of_mem_edges (by rwa [Sym2.other_spec hx])⟩

private lemma start_notMem_tail {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : u ∉ p.support.tail := by
  have h : (u :: p.support.tail).Nodup := by rw [p.cons_tail_support]; exact hp.support_nodup
  exact (List.nodup_cons.mp h).1

variable [Fintype V]

private lemma close_client {G L : SimpleGraph V} {B : Finset V} (p : ClientPath (inside G B))
    (hle : L ≤ G) (hr : L.Reachable p.s p.t) (hs : ∀ x y, L.Adj x y →
      (x ∉ B ∨ y ∉ B) ∧ (x ∈ B → x = p.s ∨ x = p.t)) :
    ∃ Q ≤ L, Good (p.graph ⊔ Q) 1 := by
  obtain ⟨q, hq⟩ := hr.symm.exists_isPath
  refine ⟨q.toSubgraph.spanningCoe, q.toSubgraph.spanningCoe_le, ?_⟩
  have inB {x} (hx : x ∈ p.walk.support) : x ∈ B := by
    obtain ⟨y, hxy⟩ := incident_of_mem_support p.diff hx
    exact hxy.2.1
  -- The two tails omit different endpoints. They cannot meet anywhere else in B.
  have dis : p.walk.support.tail.Disjoint q.support.tail := by
    intro x hx hx'
    obtain ⟨y, hxy⟩ := incident_of_mem_support (p := q) p.diff.symm (List.mem_of_mem_tail hx')
    rcases (hs x y hxy).2 (inB (List.mem_of_mem_tail hx)) with rfl | rfl
    · exact start_notMem_tail p.path hx
    · exact start_notMem_tail hq hx'
  -- A direct return edge would be an edge of L inside B.
  have long : 1 < q.length := by
    have pos : 0 < q.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne p.diff.symm)
    by_contra! h
    have he := Walk.adj_of_length_eq_one (p := q) (by omega : q.length = 1)
    exact (hs _ _ he).1.elim (· (inB p.walk.end_mem_support)) (· (inB p.walk.start_mem_support))
  have hin : inside G B ≤ G := fun _ _ h => h.1
  let a := p.walk.mapLe hin
  let b := q.mapLe hle
  have cyc : (a.append b).IsCycle :=
    (p.path.mapLe hin).isCycle_append (hq.mapLe hle)
      (by simpa only [a, b, Walk.support_mapLe_eq_support] using dis)
      (Or.inr (by simpa only [b, Walk.length_mapLe] using long))
  have eq : (a.append b).toSubgraph.spanningCoe = p.graph ⊔ q.toSubgraph.spanningCoe := by
    rw [Walk.toSubgraph_append, Subgraph.sup_spanningCoe]
    ext x y
    simp only [a, b, ClientPath.graph, sup_adj, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_mapLe]
  exact eq ▸ good_cycle cyc

/-- Retire all edges incident to `B`. Outside `B` only edges on the selected return paths
are used; unused outside–outside edges are not charged. -/
theorem pay_clients (G : SimpleGraph V) (B : Finset V) (k : ℕ)
    (P : Fin k → ClientPath (inside G B)) (L : Fin k → SimpleGraph V)
    (hP : ClientSystem (inside G B) P) (hL : OutsideSupply G B P L) :
    ∃ J, Retires G J B ∧ Good J (50 * Fintype.card V) := by
  choose Q hQ cost using fun i => close_client (P i) (hL.1 i).1 (hL.1 i).2.1 (hL.1 i).2.2
  let C (i : Fin k) := (P i).graph ⊔ Q i
  let U := ⨆ i, C i
  have hgraph (i) : (P i).graph ≤ inside G B := (P i).walk.toSubgraph.spanningCoe_le
  have hin : inside G B ≤ G := fun _ _ h => h.1
  have hU : U ≤ G := iSup_le fun i => sup_le ((hgraph i).trans hin) ((hQ i).trans (hL.1 i).1)
  have cross (i j) : Disjoint (P i).graph (Q j) := by
    apply SimpleGraph.disjoint_left.mpr
    intro x y hp hq
    have hb := hgraph i hp
    exact ((hL.1 j).2.2 _ _ (hQ j hq)).1.elim (· hb.2.1) (· hb.2.2)
  have dis : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    exact ((hP.2.2.1 i j hij).sup_right (cross i j)).sup_left
      ((cross j i).symm.sup_right ((hL.2 i j hij).mono (hQ i) (hQ j)))
  have paid : Good U k := by simpa [U] using good_iSup C (fun _ => 1) dis cost
  -- Pay leftover inside edges singly. Removing U loses at least all the client edges.
  let I := inside G B \ U
  have covered : (⨆ i, (P i).graph) ≤ U := iSup_le fun i => le_sup_left.trans (le_iSup C i)
  have rem : I ≤ inside G B \ (⨆ i, (P i).graph) := sdiff_le_sdiff_left covered
  have paidI : Good I (20 * Fintype.card V) := by
    apply good_mono (good_edges I)
    have hb := Finset.card_le_card (edgeFinset_mono rem)
    have hp := hP.2.2.2
    simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hb hp ⊢
    exact hb.trans hp
  -- The only further edges to buy are on one bipartite cut in the residual graph.
  let X := (G \ (U ⊔ I)).between (B : Set V) (B : Set V)ᶜ
  have hX : X ≤ G \ (U ⊔ I) := between_le
  have paidX : Good X (2 * Fintype.card V) := bipartite_partition X (between_isBipartite disjoint_compl_right)
  have dUI : Disjoint U I := disjoint_sdiff_self_right
  have dX : Disjoint (U ⊔ I) X := disjoint_sdiff_self_right.mono_right hX
  refine ⟨(U ⊔ I) ⊔ X, ⟨sup_le (sup_le hU (sdiff_le.trans hin)) (hX.trans sdiff_le), ?_⟩,
    good_mono (good_merge dX (good_merge dUI paid paidI) paidX) ?_⟩
  · intro v w hv h
    by_cases used : (U ⊔ I).Adj v w
    · exact Or.inl used
    · have allIn : inside G B ≤ U ⊔ I := le_sup_sdiff
      have hw : w ∉ B := fun hw => used (allIn ⟨h, hv, hw⟩)
      exact Or.inr ⟨⟨h, used⟩, Or.inl ⟨hv, hw⟩⟩
  · have hk := hP.1
    omega

end Research184
