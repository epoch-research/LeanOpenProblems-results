import Submission.Core

/-!
# Transfer of a linear bound on `EG.cost`

Encode the vertices and edges of a finite graph by natural numbers. Each piece of a partition
of the encoded edges is realized by a subgraph, with exactly the prescribed edge membership.
-/

namespace EG

open SimpleGraph Filter Asymptotics

/-- The graph predicate in the decomposition statement, independent of its namespace there. -/
abbrev IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
private theorem code_valid {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i : V ↪ ℕ) : Valid (Finset.univ.map i) (G.edgeFinset.map i.sym2Map) := by
  constructor
  · intro v hv
    obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hv)
    exact Finset.mem_map_of_mem i (Finset.mem_univ x)
  · intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
    exact fun h ↦ G.not_isDiag_of_mem_edgeFinset hd ((Sym2.isDiag_map i.injective).mp h)

/-- A walk between coded vertices in the image graph lifts edge by edge. -/
private theorem lift_walk {V : Type*} (G : SimpleGraph V) (i : V ↪ ℕ) {u v : ℕ}
    (p : (G.map i).Walk u v) (a b : V) (ha : i a = u) (hb : i b = v) :
    ∃ q : G.Walk a b, q.edges.map i.sym2Map = p.edges := by
  induction p generalizing a b with
  | nil =>
    obtain rfl : a = b := i.injective (ha.trans hb.symm)
    exact ⟨.nil, rfl⟩
  | @cons u v w h p ih =>
    obtain ⟨x, y, hxy, hx, hy⟩ := (SimpleGraph.map_adj i G u v).mp h
    have hxa : x = a := i.injective (hx.trans ha.symm)
    subst x
    obtain ⟨q, hq⟩ := ih y b hy hb
    refine ⟨q.cons hxy, ?_⟩
    change s(i a, i y) :: q.edges.map i.sym2Map = s(u, v) :: p.edges
    rw [ha, hy, hq]

open scoped Classical in
private theorem realize_piece {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i : V ↪ ℕ) {C : ES} (hc : Piece C) (hs : C ⊆ G.edgeFinset.map i.sym2Map) :
    ∃ H : G.Subgraph, IsCycleOrEdge H.coe ∧ ∀ e, e ∈ H.edgeSet ↔ i.sym2Map e ∈ C := by
  rcases hc with ⟨v, p, hp, rfl⟩ | hsingle
  · have he (e : Sym2 ℕ) (he : e ∈ p.edges) : e ∈ (G.map i).edgeSet := by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp (hs (List.mem_toFinset.mpr he))
      rw [SimpleGraph.edgeSet_map]
      exact Set.mem_image_of_mem _ (mem_edgeFinset.mp hd)
    let t := p.transfer (G.map i) he
    have ht : t.IsCycle := hp.transfer he
    obtain ⟨a, rfl⟩ : ∃ a, i a = v := by
      obtain ⟨a, _, _, ha, _⟩ := (SimpleGraph.map_adj i G v t.snd).mp (Walk.adj_snd ht.not_nil)
      exact ⟨a, ha⟩
    obtain ⟨q, hq⟩ := lift_walk G i t a a rfl rfl
    have hmap : q.map (SimpleGraph.Embedding.map i G).toHom = t := by
      apply Walk.edges_injective
      rw [Walk.edges_map]
      exact hq
    have hcy : q.IsCycle := Walk.IsCycle.of_map (hmap.symm ▸ ht)
    have hqp : q.edges.map i.sym2Map = p.edges := hq.trans (p.edges_transfer he)
    refine ⟨q.toSubgraph, Or.inl ⟨q.toSubgraph_connected.coe, ?_⟩, ?_⟩
    · intro x
      rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
      exact hcy.ncard_neighborSet_toSubgraph_eq_two (q.mem_verts_toSubgraph.mp x.2)
    · intro e
      rw [q.mem_edges_toSubgraph, List.mem_toFinset, ← hqp]
      exact (List.mem_map_of_injective i.sym2Map.injective).symm
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hsingle
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp (hs (Finset.mem_singleton_self s))
    have heG := mem_edgeFinset.mp he
    obtain ⟨H, hH⟩ : ∃ H : G.Subgraph, H.edgeSet = {e} := by
      induction e using Sym2.ind with
      | h a b => exact ⟨G.subgraphOfAdj heG, edgeSet_subgraphOfAdj heG⟩
    refine ⟨H, Or.inr ?_, ?_⟩
    · calc
        H.coe.edgeFinset.card = H.edgeSet.ncard := by
          rw [← H.image_coe_edgeSet_coe,
            Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
            Set.ncard_eq_toFinset_card']
          rfl
        _ = 1 := by simp [hH]
    · intro d
      simp only [hH, Set.mem_singleton_iff, Finset.mem_singleton, i.sym2Map.injective.eq_iff]

open scoped Classical in
private theorem realize_parts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i : V ↪ ℕ) {P : Finset ES} (hP : Parts (G.edgeFinset.map i.sym2Map) P) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
      D.card ≤ P.card := by
  have hr (C : P) := realize_piece G i (hP.1 C C.prop) (parts_subset hP C.prop)
  choose H hH hm using hr
  let D := P.attach.image H
  refine ⟨D, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans_eq Finset.card_attach⟩
  · intro K hK
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hK
    exact hH C
  · intro K hK L hL hne
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hL
    apply Set.disjoint_left.mpr
    intro e he hb
    have hCB : C.val ≠ B.val := fun h ↦ hne (congrArg H (Subtype.ext h))
    exact Finset.disjoint_left.mp (hP.2.1 C.prop B.prop hCB) ((hm C e).mp he) ((hm B e).mp hb)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨K, _, he⟩
      exact K.edgeSet_subset he
    · intro he
      have he' := Finset.mem_map_of_mem i.sym2Map (mem_edgeFinset.mpr he)
      rw [← hP.2.2] at he'
      obtain ⟨C, hc, heC⟩ := Finset.mem_biUnion.mp he'
      let a : P := ⟨C, hc⟩
      exact ⟨H a, Finset.mem_image_of_mem _ (P.mem_attach a), (hm a e).mpr heC⟩

open scoped Classical in
/-- A uniform linear bound on the coded cost gives the finite simple graph decomposition bound. -/
theorem transfer
    (h : ∃ c : ℝ, ∀ S E, Valid S E → (cost E : ℝ) ≤ c * S.card) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨_, isBigO_const_mul_self c (fun n : ℕ ↦ (n : ℝ)) atTop, ?_⟩
  intro V _ _ G
  let i : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  obtain ⟨P, hP, hcard⟩ := cost_spec (G.edgeFinset.map i.sym2Map)
  obtain ⟨D, hk, hd, hD⟩ := realize_parts G i hP
  refine ⟨D, hk, hd, (Nat.cast_le.mpr (hD.trans_eq hcard)).trans ?_⟩
  simpa only [Finset.card_map, Finset.card_univ] using hc _ _ (code_valid G i)

end EG
