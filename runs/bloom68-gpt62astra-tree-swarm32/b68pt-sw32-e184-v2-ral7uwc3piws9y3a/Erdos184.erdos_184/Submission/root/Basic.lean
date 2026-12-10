import FormalConjecturesUtil

/-! Edge partition operations used in the cycle decomposition argument. -/

open SimpleGraph
namespace EG184
open scoped Classical
noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] {G H : SimpleGraph V} {k l : ℕ}

def Piece {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

def Covered (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, Piece H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k

lemma Covered.weaken (h : Covered G k) (hkl : k ≤ l) : Covered G l := by
  obtain ⟨D,hp,hd,hc⟩ := h
  exact ⟨D,hp,hd,hc.trans hkl⟩

lemma Piece.of_iso {K : SimpleGraph W} (f : G ≃g K) (h : Piece G) : Piece K := by
  rcases h with ⟨hc,hr⟩ | he
  · refine Or.inl ⟨f.connected_iff.mp hc, ?_⟩
    intro v
    obtain ⟨u,rfl⟩ := f.surjective v
    rw [f.degree_eq]
    exact hr u
  · exact Or.inr (f.card_edgeFinset_eq.symm.trans he)

private lemma union_spec {K : SimpleGraph V} (D : Finset K.Subgraph) (E : Set (Sym2 V)) :
    (⋃ p ∈ D, p.edgeSet) = E ↔ ∀ e, (∃ p ∈ D, e ∈ p.edgeSet) ↔ e ∈ E := by
  simp only [Set.ext_iff, Set.mem_iUnion, exists_prop]

/-- Transport a partition into a graph containing an injective copy. -/
lemma Covered.packCopy {K : SimpleGraph W} (h : Covered G k) (f : G.Copy K) :
    ∃ D : Finset K.Subgraph, (∀ T ∈ D, Piece T.coe) ∧
      Set.PairwiseDisjoint (D : Set K.Subgraph) (fun p ↦ p.edgeSet) ∧
      (⋃ p ∈ D, p.edgeSet) = Sym2.map f '' G.edgeSet ∧ D.card ≤ k := by
  obtain ⟨D, hp, ⟨hd, hu⟩, hk⟩ := h
  refine ⟨D.image (Subgraph.map f.toHom), ?_, ?_, ?_, (Finset.card_image_le).trans hk⟩
  · intro T hT
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    exact (hp S hS).of_iso (f.isoSubgraphMap S)
  · rintro _ hT _ hU hne
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hU
    change Disjoint (S.map f.toHom).edgeSet (R.map f.toHom).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    apply Set.disjoint_image_image
    intro a ha b hb heq
    have he := (Sym2.map.injective f.injective) heq
    exact Set.disjoint_left.mp (hd hS hR (fun h ↦ hne (h ▸ rfl))) ha (he ▸ hb)
  · apply (union_spec ..).mpr
    have hU := (union_spec ..).mp hu
    intro e
    constructor
    · rintro ⟨T,ht,he⟩
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨a,ha,rfl⟩ := Subgraph.edgeSet_map .. ▸ he
      exact ⟨a,(hU a).mp ⟨S,hs,ha⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨S,hs,has⟩ := (hU a).mpr ha
      exact ⟨S.map f.toHom, Finset.mem_image_of_mem _ hs,
        (Subgraph.edgeSet_map ..).symm ▸ Set.mem_image_of_mem _ has⟩

lemma Covered.map (h : Covered G k) (e : V ↪ W) : Covered (G.map e) k := by
  classical
  obtain ⟨D,hp,hd,hu,hk⟩ := h.packCopy (SimpleGraph.Embedding.map e G).toCopy
  exact ⟨D,hp,⟨hd,hu.trans (SimpleGraph.edgeSet_map e G).symm⟩,hk⟩

lemma Covered.sup (h₁ : Covered G k) (h₂ : Covered H l) (hd : Disjoint G H) :
    Covered (G ⊔ H) (k + l) := by
  classical
  obtain ⟨D,hD,hdD,huD,hk⟩ := h₁.packCopy (Copy.ofLE G (G ⊔ H) le_sup_left)
  obtain ⟨T,hT,hdT,huT,hl⟩ := h₂.packCopy (Copy.ofLE H (G ⊔ H) le_sup_right)
  simp only [Copy.coe_ofLE, Sym2.map_id, Set.image_id] at huD huT
  have hx : ∀ a ∈ D, ∀ b ∈ T, Disjoint a.edgeSet b.edgeSet := by
    intro a ha b hb
    refine (disjoint_edgeSet.mpr hd).mono ?_ ?_
    · intro e he
      exact (union_spec .. |>.mp huD e).mp ⟨a,ha,he⟩
    · intro e he
      exact (union_spec .. |>.mp huT e).mp ⟨b,hb,he⟩
  refine ⟨D ∪ T, ?_, ⟨?_,?_⟩,(Finset.card_union_le ..).trans (Nat.add_le_add hk hl)⟩
  · intro a ha
    exact (Finset.mem_union.mp ha).elim (hD _) (hT _)
  · intro a ha b hb hne
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact hdD ha hb hne
    · exact hx _ ha _ hb
    · exact (hx _ hb _ ha).symm
    · exact hdT ha hb hne
  · rw [SimpleGraph.edgeSet_sup, ←huD, ←huT]
    ext e
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_union, Set.mem_union]
    grind

lemma covered_bot : Covered (⊥ : SimpleGraph V) 0 := by
  refine ⟨∅, by simp, ⟨by simp, by simp⟩, by simp⟩

lemma covered_single_subgraph {K : SimpleGraph V} (T : K.Subgraph) (hT : Piece T.coe)
    (hcover : T.edgeSet = K.edgeSet) : Covered K 1 := by
  refine ⟨{T},by simpa using hT,⟨by simp, by simpa using hcover⟩,by simp⟩

lemma Subgraph_piece_card_one {K : SimpleGraph V} (T : K.Subgraph) (hT : T.edgeSet.ncard = 1) :
    Piece T.coe := by
  right
  rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
  rw [← T.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)] at hT
  exact hT

lemma covered_card_edges (K : SimpleGraph V) : Covered K K.edgeFinset.card := by
  classical
  have he (e : Sym2 V) (he : e ∈ K.edgeSet) : ∃ T : K.Subgraph, T.edgeSet = {e} := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨K.subgraphOfAdj he, edgeSet_subgraphOfAdj he⟩
  let mk (e : K.edgeSet) : K.Subgraph := (he e e.2).choose
  have hm (e : K.edgeSet) : (mk e).edgeSet = {e.val} := (he e e.2).choose_spec
  refine ⟨Finset.univ.image mk, ?_, ⟨?_,?_⟩, ?_⟩
  · intro T hT
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hT
    apply Subgraph_piece_card_one
    simp [hm]
  · intro T hT S hS hn
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨e',_,rfl⟩ := Finset.mem_image.mp hS
    change Disjoint (mk e).edgeSet (mk e').edgeSet
    simpa [hm] using (show (e : Sym2 V) ≠ e' from fun he ↦ hn (congrArg mk (Subtype.ext he)))
  · apply (union_spec ..).mpr
    intro e
    constructor
    · rintro ⟨T,_,he⟩
      exact T.edgeSet_subset he
    · intro he
      exact ⟨mk ⟨e,he⟩, Finset.mem_image_of_mem mk (Finset.mem_univ _), by simp [hm]⟩
  · exact Finset.card_image_le.trans (by simp [SimpleGraph.edgeFinset])

lemma covered_walk_cycle {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Covered p.toSubgraph.spanningCoe 1 := by
  classical
  let T : p.toSubgraph.spanningCoe.Subgraph :=
    { verts := p.toSubgraph.verts, Adj := p.toSubgraph.Adj,
      adj_sub := fun h ↦ h, edge_vert := p.toSubgraph.edge_vert, symm := p.toSubgraph.symm }
  apply covered_single_subgraph T _ rfl
  left
  refine ⟨p.toSubgraph_connected.coe, ?_⟩
  intro w
  rw [← card_neighborSet_eq_degree]
  apply Eq.trans (@Nat.card_eq_fintype_card _ (Subtype.fintype _)).symm
  change Nat.card (p.toSubgraph.coe.neighborSet w) = 2
  rw [Nat.card_congr (Subgraph.coeNeighborSetEquiv (G' := p.toSubgraph) w)]
  simpa [Set.ncard] using
    hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.2)

noncomputable def cost (G : SimpleGraph V) : ℕ :=
  Nat.find (⟨_, covered_card_edges G⟩ : ∃ k, Covered G k)

lemma cost_covered : Covered G (cost G) := Nat.find_spec (⟨_, covered_card_edges G⟩ : ∃ k, Covered G k)
lemma cost_le : cost G ≤ k ↔ Covered G k :=
  ⟨fun h ↦ cost_covered.weaken h, fun h ↦ Nat.find_min' _ h⟩
lemma cost_le_card_edges : cost G ≤ G.edgeFinset.card := cost_le.mpr (covered_card_edges _)
lemma cost_sup_le (hd : Disjoint G H) : cost (G ⊔ H) ≤ cost G + cost H :=
  cost_le.mpr (cost_covered.sup cost_covered hd)
lemma cost_walk_cycle_le {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    cost p.toSubgraph.spanningCoe ≤ 1 := cost_le.mpr (covered_walk_cycle hp)

lemma cost_of_support (s : Set V) (h : G.support ⊆ s) : cost G ≤ cost (G.induce s) := by
  classical
  apply cost_le.mpr
  convert (cost_covered (G := G.induce s)).map (Function.Embedding.subtype s) using 1
  ext u v
  rw [map_adj]
  constructor
  · intro huv
    exact ⟨⟨u,h ⟨v,huv⟩⟩, ⟨v,h ⟨u,huv.symm⟩⟩, huv,rfl,rfl⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩,ha,rfl,rfl⟩
    exact ha

end
end EG184
