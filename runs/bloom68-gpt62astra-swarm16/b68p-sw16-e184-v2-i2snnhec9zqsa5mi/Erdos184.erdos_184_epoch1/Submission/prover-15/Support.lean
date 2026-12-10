import Submission.Reduction

/-! # Decomposition transport and support lemmas -/

open SimpleGraph
open scoped Classical
namespace Erdos184.Reduction

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

lemma Good.mono {a b : ℕ} (h : Good G a) (hab : a ≤ b) : Good G b := by
  obtain ⟨D,h₁,h₂,h₃⟩ := h
  exact ⟨D,h₁,h₂,h₃.trans hab⟩

lemma Piece.iso (e : G ≃g H) (hg : Piece G) : Piece H := by
  classical
  rcases hg with ⟨hc,hr⟩ | he
  · refine Or.inl ⟨e.connected_iff.mp hc, fun v ↦ ?_⟩
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [← card_neighborSet_eq_degree, ← Fintype.card_congr (e.mapNeighborSet w), card_neighborSet_eq_degree]
    exact hr w
  · right
    rw [edgeFinset_card] at he ⊢
    rwa [← Fintype.card_congr e.mapEdgeSet]

lemma piece_of_cycle {v : V} {p : G.Walk v v} (hp : p.IsCycle) : Piece p.toSubgraph.coe := by
  classical
  refine Or.inl ⟨p.toSubgraph_connected, fun w ↦ ?_⟩
  rw [Subgraph.coe_degree, ← Subgraph.finset_card_neighborSet_eq_degree,
    Set.toFinset_card, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.prop)

/-- Relabel a decomposition along an injection, isolating all vertices outside its image. -/
lemma Good.map {k : ℕ} (hg : Good G k) (f : V ↪ W) : Good (G.map f) k := by
  classical
  obtain ⟨D,hd,⟨hdis,hun⟩,hk⟩ := hg
  let i := SimpleGraph.Embedding.map f G
  let φ : G.Subgraph → (G.map f).Subgraph := Subgraph.map i.toHom
  have hφ (X : G.Subgraph) : (φ X).edgeSet = f.sym2Map '' X.edgeSet := Subgraph.edgeSet_map _ _
  refine ⟨D.image φ,?_,⟨?_,?_⟩,Finset.card_image_le.trans hk⟩
  · intro X hX
    rcases Finset.mem_image.mp hX with ⟨Y,hY,rfl⟩
    exact (hd _ hY).iso (i.toCopy.isoSubgraphMap _)
  · intro X hX Y hY hne
    rcases Finset.mem_image.mp hX with ⟨S,hS,rfl⟩
    rcases Finset.mem_image.mp hY with ⟨T,hT,rfl⟩
    change Disjoint (φ S).edgeSet (φ T).edgeSet
    rw [hφ,hφ,Set.disjoint_image_iff f.sym2Map.injective]
    exact hdis hS hT (fun he ↦ hne (congrArg φ he))
  · rw [edgeSet_map, ← hun]
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨X,⟨Y,hY,rfl⟩,hz⟩
      obtain ⟨x,hx,hz⟩ := hφ Y ▸ hz
      exact ⟨x,⟨Y,hY,hx⟩,hz⟩
    · rintro ⟨x,⟨Y,hY,hx⟩,rfl⟩
      exact ⟨φ Y,⟨Y,hY,rfl⟩, hφ Y ▸ Set.mem_image_of_mem _ hx⟩

/-- Inducing on a vertex set containing all nonisolated vertices preserves the existence
of a bounded decomposition, in the direction needed for lifting a local proof. -/
lemma Good.of_induce {s : Set V} {k : ℕ} (hs : G.support ⊆ s) (hg : Good (G.induce s) k) : Good G k := by
  classical
  let f : s ↪ V := Function.Embedding.subtype _
  have hh : (G.induce s).map f = G := by
    ext v w
    rw [map_adj]
    refine ⟨?_,fun ha ↦ ?_⟩
    · rintro ⟨u,t,hu,rfl,rfl⟩
      exact hu
    · exact ⟨⟨_,hs ha.mem_support_left⟩,⟨_,hs ha.mem_support_right⟩,ha,rfl,rfl⟩
  exact hh ▸ hg.map f

lemma Good.of_le {F : SimpleGraph V} {k l : ℕ} (h : F ≤ G) (hF : Good F k) (hR : Good (G \ F) l) :
    Good G (l+k) := by
  have := combine (disjoint_sdiff_self_left : Disjoint (G \ F) F) hR hF
  rwa [sdiff_sup_cancel h] at this

lemma of_even_subsets {k : ℕ} (heven : ∀ F ≤ G, (∀ v, Even (F.degree v)) → Good F k) :
    Good G (Fintype.card V + k) := by
  classical
  obtain ⟨F,hFG,hF,hc⟩ := exists_even (G := G)
  exact Good.of_le hFG (heven _ hFG hF) ((singleton_pieces _).mono hc)

/-- The Eulerian bipartite theorem implies the unrestricted bipartite theorem with `n` more pieces. -/
lemma of_even_bipartite {k : ℕ} (hg : G.IsBipartite)
    (heven : ∀ F : SimpleGraph V, F.IsBipartite → (∀ v, Even (F.degree v)) → Good F k) :
    Good G (Fintype.card V + k) := by
  apply of_even_subsets
  intro F hF h
  exact heven F ⟨hg.some.comp (Hom.ofLE hF)⟩ h

/-- Package a partition of the edge set indexed by any finite type. -/
lemma Good.of_iUnion {ι : Type*} [Fintype ι] (X : ι → G.Subgraph)
    (hp : ∀ i, Piece (X i).coe) (hdis : Pairwise fun i j ↦ Disjoint (X i).edgeSet (X j).edgeSet)
    (hu : (⋃ i, (X i).edgeSet) = G.edgeSet) : Good G (Fintype.card ι) := by
  classical
  refine ⟨Finset.univ.image X, ?_, ⟨?_,?_⟩,?_⟩
  · intro H hH
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hH
    exact hp i
  · intro H hH K hK hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hK
    exact hdis fun he ↦ hne (congrArg X he)
  · simpa using hu
  · simpa using (Finset.card_image_le (f := X) (s := Finset.univ))

/-- Edge-disjoint simple cycles covering the graph provide a decomposition. -/
lemma Good.of_cycles {ι : Type*} [Fintype ι] (v : ι → V) (w : (i : ι) → G.Walk (v i) (v i))
    (hc : ∀ i, (w i).IsCycle) (hd : Pairwise fun i j ↦ Disjoint (w i).edgeSet (w j).edgeSet)
    (hu : (⋃ i, (w i).edgeSet) = G.edgeSet) : Good G (Fintype.card ι) := by
  refine Good.of_iUnion (fun i ↦ (w i).toSubgraph) (fun i ↦ piece_of_cycle (hc i)) ?_ ?_
  · simpa only [Walk.edgeSet_toSubgraph] using hd
  · simpa only [Walk.edgeSet_toSubgraph] using hu

end Erdos184.Reduction
