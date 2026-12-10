import Submission.Graph.Basic

/-!
# From labeled edge partitions to subgraph decompositions

An embedding of the vertices into `ℕ` also embeds unordered edges. We lift each
list cycle along this embedding to a walk in the original graph, keeping its
edge set exactly, rather than taking the subgraph induced by its vertices.
-/

open SimpleGraph

universe u

namespace CyclePartition.Bridge

section Pieces

variable {V : Type u} [Fintype V]

private noncomputable def labelledEdges (G : SimpleGraph V) (f : V ↪ ℕ) : Edges :=
  open scoped Classical in G.edgeFinset.map f.sym2Map

/-- A labeled edge can be lifted in the specified orientation. -/
private theorem lift_adj {G : SimpleGraph V} {f : V ↪ ℕ} {a b : ℕ}
    (he : s(a,b) ∈ labelledEdges G f) :
    ∃ x y : V, G.Adj x y ∧ f x = a ∧ f y = b := by
  classical
  apply (map_adj f G a b).mp
  change s(a,b) ∈ (G.map f).edgeSet
  rw [edgeSet_map, ← G.coe_edgeFinset, ← Finset.coe_map]
  exact he

/-- Lift a nonempty chain of edges. Injectivity identifies the two lifts of
    the shared vertex when we prepend the first edge. -/
private theorem lift_chain (G : SimpleGraph V) (f : V ↪ ℕ) (a b : ℕ) (l : List ℕ)
    (he : pathEdges ((a :: l) ++ [b]) ⊆ labelledEdges G f) :
    ∃ (x y : V) (w : G.Walk x y), f x = a ∧ f y = b ∧
      w.support.map f = (a :: l) ++ [b] := by
  induction l generalizing a with
  | nil =>
    obtain ⟨x, y, hxy, rfl, rfl⟩ := lift_adj (he (show s(a,b) ∈ _ by simp [pathEdges]))
    exact ⟨x, y, hxy.toWalk, rfl, rfl, rfl⟩
  | cons c l ih =>
    obtain ⟨x, y, hxy, hx, hy⟩ := lift_adj (he (show s(a,c) ∈ _ by simp [pathEdges]))
    have ht : pathEdges ((c :: l) ++ [b]) ⊆ labelledEdges G f := by
      intro e h
      exact he (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
    obtain ⟨z, t, w, hz, ht', hw⟩ := ih c ht
    obtain rfl : y = z := f.injective (hy.trans hz.symm)
    exact ⟨x, t, w.cons hxy, hx, ht', by simp [hw, hx]⟩

omit [Fintype V] in
private theorem edges_eq_links {G : SimpleGraph V} (f : V ↪ ℕ) {x y : V} (w : G.Walk x y) :
    w.edges.map f.sym2Map = links (w.support.map f) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [Walk.edges_cons, List.map_cons, ih, Walk.support_cons, List.map_cons, ← w.cons_tail_support]
    rfl

/-- Closing a simple labeled vertex list of length at least three produces an
    ambient cycle. Its edge set, relabeled, is exactly `cycleEdges a l`. -/
private theorem lift_cycle (G : SimpleGraph V) (f : V ↪ ℕ) (a : ℕ) (l : List ℕ)
    (hn : (a :: l).Nodup) (hl : 2 ≤ l.length) (he : cycleEdges a l ⊆ labelledEdges G f) :
    ∃ c : G.Cycle, f.sym2Map '' c.walk.toSubgraph.edgeSet = ↑(cycleEdges a l) := by
  obtain ⟨x, y, w, hx, hy, hw⟩ := lift_chain G f a a l he
  obtain rfl : y = x := f.injective (hy.trans hx.symm)
  have hlen : 3 ≤ w.length := by
    have h := congrArg List.length hw
    simp only [List.length_map, Walk.length_support, List.length_append, List.length_cons,
      List.length_nil] at h
    omega
  have hc : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨Walk.IsPath.mk' ?_, hlen⟩
    rw [w.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))]
    apply List.Nodup.of_map f
    rw [List.map_tail, hw, List.cons_append, List.tail_cons]
    exact (List.perm_append_singleton a l).nodup_iff.mpr hn
  refine ⟨⟨_, w, hc⟩, ?_⟩
  change f.sym2Map '' w.toSubgraph.edgeSet = ↑(cycleEdges a l)
  have hedge := (edges_eq_links f w).trans (congrArg links hw)
  ext e
  simp only [Set.mem_image, Walk.mem_edges_toSubgraph, Finset.mem_coe, cycleEdges, pathEdges,
    List.mem_toFinset, ← hedge, List.mem_map]

open scoped Classical in
private theorem cycle_shape {G : SimpleGraph V} (c : G.Cycle) :
    c.walk.toSubgraph.coe.Connected ∧ c.walk.toSubgraph.coe.IsRegularOfDegree 2 := by
  refine ⟨c.walk.toSubgraph_connected.coe, fun w ↦ ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact c.isCycle.ncard_neighborSet_toSubgraph_eq_two (c.walk.mem_verts_toSubgraph.mp w.property)

open scoped Classical in
private theorem singleton_shape {G : SimpleGraph V} {H : G.Subgraph} {e : Sym2 V}
    (h : H.edgeSet = {e}) : H.coe.edgeFinset.card = 1 := by
  have hcard : H.edgeSet.ncard = H.coe.edgeFinset.card := by
    rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective), Set.ncard_eq_toFinset_card']
    rfl
  rw [← hcard, h, Set.ncard_singleton]

open scoped Classical in
private theorem realize {G : SimpleGraph V} {f : V ↪ ℕ} {p : Edges}
    (hp : p ⊆ labelledEdges G f) (hlegal : Legal p) :
    ∃ H : G.Subgraph,
      ((H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      f.sym2Map '' H.edgeSet = ↑p := by
  rcases hlegal with h | ⟨a, l, hn, hl, rfl⟩
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨x, y, hxy, rfl, rfl⟩ := lift_adj (hp (Finset.mem_singleton_self s(a,b)))
      refine ⟨G.subgraphOfAdj hxy, Or.inr (singleton_shape (edgeSet_subgraphOfAdj hxy)), ?_⟩
      simp only [edgeSet_subgraphOfAdj, Set.image_singleton, Finset.coe_singleton,
        Function.Embedding.sym2Map_apply, Sym2.map_mk]
  · obtain ⟨c, hc⟩ := lift_cycle G f a l hn hl hp
    exact ⟨_, Or.inl (cycle_shape c), hc⟩

end Pieces

open scoped Classical in
/-- A uniform bound for list partitions of finite natural-number edge sets
    gives the same bound for decompositions on any finite vertex type. -/
theorem decomposition {K : ℕ}
    (h : ∀ (S : Vertices) (E : Edges), On S E → Bound E (K * S.card))
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ K * Fintype.card V := by
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  let S : Vertices := Finset.univ.map f
  have hOn : On S (labelledEdges G f) := by
    intro a b he
    obtain ⟨x, y, hxy, rfl, rfl⟩ := lift_adj he
    exact ⟨f.injective.ne hxy.ne, Finset.mem_map_of_mem f (Finset.mem_univ x),
      Finset.mem_map_of_mem f (Finset.mem_univ y)⟩
  obtain ⟨ps, hs, hlegal, hlen⟩ := h S (labelledEdges G f) hOn
  let P := ps.toFinset
  have hlist (p : P) : p.val ∈ ps := List.mem_toFinset.mp p.property
  have pieces (p : P) := realize (G := G) (f := f) (p := p.val)
    (fun e he ↦ (hs.2 e).mpr ⟨_, hlist p, he⟩) (hlegal _ (hlist p))
  choose F hshape hlabel using pieces
  have hmem (p : P) (e : Sym2 V) : e ∈ (F p).edgeSet ↔ f.sym2Map e ∈ p.val := by
    change _ ↔ f.sym2Map e ∈ (↑p.val : Set _)
    rw [← hlabel p, f.sym2Map.injective.mem_set_image]
  let D := P.attach.image F
  have hD (H : G.Subgraph) : H ∈ D ↔ ∃ p : P, F p = H := by simp [D]
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨p, rfl⟩ := (hD _).mp hH
    exact hshape p
  · intro H hH J hJ hne
    obtain ⟨p, rfl⟩ := (hD _).mp hH
    obtain ⟨q, rfl⟩ := (hD _).mp hJ
    have hpq : p.val ≠ q.val := fun heq ↦ hne (congrArg F (Subtype.ext heq))
    have hd := hs.1.forall (hlist p) (hlist q) hpq
    exact Set.disjoint_left.mpr fun {e} hep heq ↦
      Finset.disjoint_left.mp hd ((hmem p e).mp hep) ((hmem q e).mp heq)
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      have hm : f.sym2Map e ∈ labelledEdges G f :=
        Finset.mem_map_of_mem _ (mem_edgeFinset.mpr he)
      obtain ⟨p, hp, hep⟩ := (hs.2 _).mp hm
      let i : P := ⟨p, List.mem_toFinset.mpr hp⟩
      exact ⟨F i, (hD _).mpr ⟨i, rfl⟩, (hmem i e).mpr hep⟩
  · calc
      D.card ≤ P.attach.card := Finset.card_image_le
      _ = P.card := Finset.card_attach
      _ ≤ ps.length := ps.toFinset_card_le
      _ ≤ K * Fintype.card V := by simpa [S] using hlen

end CyclePartition.Bridge
