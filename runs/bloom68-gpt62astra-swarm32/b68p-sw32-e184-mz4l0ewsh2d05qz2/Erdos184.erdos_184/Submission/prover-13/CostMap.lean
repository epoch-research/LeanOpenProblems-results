import Submission.Cost

/-! # Transporting cycle-and-edge partitions across vertex embeddings

An embedding that hits every non-isolated vertex transports partitions in both directions. The
subgraphs in a partition are allowed to contain isolated vertices besides their edges, so in the
pullback direction we distinguish one-edge pieces from cycles.
-/

namespace Erdos184Aux

open SimpleGraph
open scoped Classical

variable {U V : Type*} [Fintype U] [Fintype V] {G : SimpleGraph U} {K : SimpleGraph V}

private theorem mGood_iso (f : G ≃g K) (h : Good G) : Good K := by
  classical
  rcases h with ⟨h, hd⟩ | h
  · refine Or.inl ⟨f.connected_iff.mp h, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [f.degree_eq, hd x]
  · exact Or.inr (f.card_edgeFinset_eq.symm.trans h)

private theorem mGood_map (e : G ↪g K) {A : G.Subgraph} (h : Good A.coe) :
    Good (A.map e.toHom).coe := mGood_iso (e.toCopy.isoSubgraphMap A) h

omit [Fintype U] [Fintype V] in
private lemma emap_comap (e : G ↪g K) (A : K.Subgraph) (z : Sym2 U) :
    z ∈ (A.comap e.toHom).edgeSet ↔ Sym2.map e z ∈ A.edgeSet := by
  induction z using Sym2.ind with | h x y =>
    change (G.Adj x y ∧ A.Adj (e x) (e y)) ↔ A.Adj (e x) (e y)
    exact ⟨And.right, fun h ↦ ⟨e.map_adj_iff.mp (A.adj_sub h), h⟩⟩

omit [Fintype U] [Fintype V] in
private lemma edge_in_image (e : G ↪g K) (he : K.support ⊆ Set.range e)
    {z : Sym2 V} (hz : z ∈ K.edgeSet) : ∃ w : Sym2 U, w ∈ G.edgeSet ∧ Sym2.map e w = z := by
  induction z using Sym2.ind with | h x y =>
    change K.Adj x y at hz
    obtain ⟨a, rfl⟩ := he (show x ∈ K.support from ⟨y, hz⟩)
    obtain ⟨b, rfl⟩ := he (show y ∈ K.support from ⟨_, hz.symm⟩)
    exact ⟨s(a,b), e.map_adj_iff.mp hz, rfl⟩

omit [Fintype U] [Fintype V] in
private lemma mapped_back_edges (e : G ↪g K) (he : K.support ⊆ Set.range e)
    (A : K.Subgraph) : Sym2.map e '' (A.comap e.toHom).edgeSet = A.edgeSet := by
  ext z
  refine ⟨fun ⟨w, hw, hw'⟩ ↦ hw' ▸ (emap_comap e A w).mp hw, fun hz ↦ ?_⟩
  obtain ⟨w, -, rfl⟩ := edge_in_image e he (A.edgeSet_subset hz)
  exact ⟨w, (emap_comap e A w).mpr hz, rfl⟩

private theorem mGood_comap (e : G ↪g K) (he : K.support ⊆ Set.range e) {A : K.Subgraph}
    (h : Good A.coe) : Good (A.comap e.toHom).coe := by
  classical
  rcases h with ⟨hC, hR⟩ | hE
  · have hverts : A.verts ⊆ Set.range e := by
      intro v hv
      have hd : A.coe.degree ⟨v,hv⟩ = 2 := by convert! hR ⟨v,hv⟩ using 1; congr 1; exact Subsingleton.elim _ _
      obtain ⟨w, hw⟩ := (A.coe.degree_pos_iff_exists_adj ⟨v,hv⟩).mp (by omega)
      exact he ⟨w.val,A.adj_sub hw⟩
    have hid : (A.comap e.toHom).map e.toHom = A := by
      ext u v
      · change u ∈ e '' (e ⁻¹' A.verts) ↔ u ∈ A.verts
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hu; obtain ⟨x,rfl⟩ := hverts hu; exact ⟨x,hu,rfl⟩
      · change (∃ a b, (G.Adj a b ∧ A.Adj (e a) (e b)) ∧ e a = u ∧ e b = v) ↔ A.Adj u v
        constructor
        · rintro ⟨a,b,ha,rfl,rfl⟩; exact ha.2
        · intro h; obtain ⟨a,rfl⟩ := hverts (A.edge_vert h)
          obtain ⟨b,rfl⟩ := hverts (A.edge_vert h.symm)
          exact ⟨a,b,⟨e.map_adj_iff.mp (A.adj_sub h),h⟩,rfl,rfl⟩
    apply mGood_iso (e.toCopy.isoSubgraphMap (A.comap e.toHom)).symm
    rw [hid]
    exact Or.inl ⟨hC, hR⟩
  · right
    calc
      _ = (A.comap e.toHom).edgeSet.ncard := by convert! (Erdos184Prep.ncard_edgeSet_eq_card_coe_edgeFinset _).symm
      _ = (Sym2.map e '' (A.comap e.toHom).edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)).symm
      _ = _ := by rw [mapped_back_edges e he A,Erdos184Prep.ncard_edgeSet_eq_card_coe_edgeFinset A]; convert! hE

/-- Map a partition through a vertex embedding that misses only isolated vertices. -/
theorem emb_push_decomposition (e : G ↪g K) (he : K.support ⊆ Set.range e)
    {D : Finset G.Subgraph} (h : ∀ A ∈ D, Good A.coe) (hD : IsDecomposition G D) :
    ∃ E : Finset K.Subgraph, (∀ A ∈ E, Good A.coe) ∧ IsDecomposition K E ∧ E.card ≤ D.card := by
  classical
  refine ⟨D.image (fun Z ↦ Z.map e.toHom), ?_, ⟨?_, ?_⟩, Finset.card_image_le⟩
  · intro A hA
    obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp hA
    exact mGood_map e (h Z hZ)
  · intro A hA B hB hab
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp hB
    have hs := hD.1 hY hZ (fun h ↦ hab (congrArg (fun z : G.Subgraph ↦ z.map e.toHom) h))
    change Disjoint (Y.map e.toHom).edgeSet (Z.map e.toHom).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective) hs
  · apply Set.Subset.antisymm
    · intro z hz; obtain ⟨A,-,hz⟩ := Set.mem_iUnion₂.mp hz; exact A.edgeSet_subset hz
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := edge_in_image e he hz
      rw [← hD.2] at hw
      obtain ⟨A, hA, hw⟩ := Set.mem_iUnion₂.mp hw
      refine Set.mem_iUnion₂.mpr ⟨A.map e.toHom, Finset.mem_image_of_mem _ hA, ?_⟩
      exact Subgraph.edgeSet_map _ _ ▸ Set.mem_image_of_mem _ hw

/-- Pull a partition back through a vertex embedding that misses only isolated vertices. -/
theorem emb_pull_decomposition (e : G ↪g K) (he : K.support ⊆ Set.range e)
    {D : Finset K.Subgraph} (h : ∀ A ∈ D, Good A.coe) (hD : IsDecomposition K D) :
    ∃ E : Finset G.Subgraph, (∀ A ∈ E, Good A.coe) ∧ IsDecomposition G E ∧ E.card ≤ D.card := by
  classical
  refine ⟨D.image (fun Z ↦ Z.comap e.toHom), ?_, ⟨?_, ?_⟩, Finset.card_image_le⟩
  · intro A hA; obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp hA
    exact mGood_comap e he (h Z hZ)
  · intro A hA B hB hab
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp hB
    have hs := hD.1 hY hZ (fun h ↦ hab (congrArg (fun z : K.Subgraph ↦ z.comap e.toHom) h))
    exact Set.disjoint_left.mpr fun {x} hz hz' ↦ Set.disjoint_left.mp hs ((emap_comap e Y _).mp hz)
      ((emap_comap e Z _).mp hz')
  · apply Set.Subset.antisymm
    · intro z hz; obtain ⟨A,-,hz⟩ := Set.mem_iUnion₂.mp hz; exact A.edgeSet_subset hz
    · intro z hz
      have hez := e.map_mem_edgeSet_iff.mpr hz
      rw [← hD.2] at hez
      obtain ⟨A, hA, hw⟩ := Set.mem_iUnion₂.mp hez
      exact Set.mem_iUnion₂.mpr ⟨A.comap e.toHom, Finset.mem_image_of_mem _ hA,
        (emap_comap e A _).mpr hw⟩



/-- Embeddings that miss only isolated vertices preserve the partition cost. -/
theorem cost_eq_of_emb (e : G ↪g K) (h : K.support ⊆ Set.range e) : cost G = cost K := by
  classical
  apply Nat.le_antisymm
  · obtain ⟨D,hg,hd,hc⟩ := cost_spec K
    obtain ⟨E,hg',hd',hc'⟩ := emb_pull_decomposition e h hg hd
    exact (cost_le_of_decomp E hg' hd').trans (hc'.trans_eq hc)
  · obtain ⟨D,hg,hd,hc⟩ := cost_spec G
    obtain ⟨E,hg',hd',hc'⟩ := emb_push_decomposition e h hg hd
    exact (cost_le_of_decomp E hg' hd').trans (hc'.trans_eq hc)

@[simp] theorem cost_map_eq (G : SimpleGraph U) (e : U ↪ V) : cost (G.map e) = cost G := by
  apply (cost_eq_of_emb (.map e G) ?_).symm
  rw [support_map]
  rintro _ ⟨v,-,rfl⟩
  exact ⟨v,rfl⟩

omit [Fintype U] in
/-- The cost is unchanged after discarding isolated vertices outside a finite vertex set. -/
theorem cost_subtype_eq (K : SimpleGraph V) (Z : Finset V) (h : K.support ⊆ (Z : Set V)) :
    cost K = cost (K.induce (Z : Set V)) := by
  classical
  refine (cost_eq_of_emb (Embedding.induce _) ?_).symm
  intro v hv
  exact ⟨⟨v,h hv⟩,rfl⟩

omit [Fintype U] in
theorem cost_subtype {K : SimpleGraph V} {Z : Finset V} (h : K.support ⊆ (Z : Set V)) :
    cost K ≤ cost (K.induce (Z : Set V)) := (cost_subtype_eq K Z h).le

end Erdos184Aux
