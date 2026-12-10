import Submission.ToolPieces

/-! Edge blocks under injective changes of vertex type, including embeddings that
add isolated vertices. No inhabitedness or spanning hypothesis is needed. -/
namespace EG
open SimpleGraph Finset
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
variable {V W : Type*} {G : SimpleGraph V}

private theorem map_walk_edges {v w : V} (p : G.Walk v w) (f : V ↪ W) :
    p.edges.toFinset.map f.sym2Map = (p.map (Embedding.map f G).toHom).edges.toFinset := by
  ext e; simp only [mem_map,List.mem_toFinset,Walk.edges_map,List.mem_map]; rfl

theorem PointPiece.map {T : Finset (Sym2 V)} (h : PointPiece G T) (f : V ↪ W) :
    PointPiece (G.map f) (T.map f.sym2Map) := by
  rcases h with ⟨e,he,rfl⟩ | ⟨v,p,hp,rfl⟩
  · exact Or.inl ⟨_, (Embedding.map f G).map_mem_edgeSet_iff.mpr he, map_singleton ..⟩
  · exact Or.inr ⟨_,_,hp.map (f := (Embedding.map f G).toHom) f.injective,map_walk_edges p f⟩

/-- Every legal block in the target comes from a legal block in the source.
For a cycle, all its vertices belong to the range, so induce there *before*
applying the inverse. This also works for an empty source type. -/
theorem PointPiece.exists_of_map {S : Finset (Sym2 W)} {f : V ↪ W} (h : PointPiece (G.map f) S) :
    ∃ T, PointPiece G T ∧ T.map f.sym2Map = S := by
  rcases h with ⟨e,he,rfl⟩ | ⟨v,p,hp,rfl⟩
  · obtain ⟨d,hd,rfl⟩ := edgeSet_map f G ▸ he
    exact ⟨{d}, Or.inl ⟨d,hd,rfl⟩, map_singleton ..⟩
  · let S := Set.range f
    have inS (z) (hz : z ∈ p.support) : z ∈ S := by
      obtain ⟨e,he,hz'⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hz
      obtain ⟨d,_,rfl⟩ := edgeSet_map f G ▸ p.edges_subset_edgeSet he
      obtain ⟨a,_,rfl⟩ := Sym2.mem_map.mp hz'; exact Set.mem_range_self a
    let w := p.induce S inS
    let k : (G.map f).induce S →g G :=
      ⟨(Equiv.ofInjective f f.injective).symm,fun {a b} hab ↦ (map_adj_apply (f := f)).mp (by
        simpa only [Equiv.apply_ofInjective_symm] using (show (G.map f).Adj a.val b.val from hab))⟩
    have inc : (Embedding.map f G).toHom.comp k = (Embedding.induce (G := G.map f) S).toHom := by
      ext z; exact Equiv.apply_ofInjective_symm f.injective z
    have hw : w.IsCycle := Walk.IsCycle.of_map (f := (Embedding.induce (G := G.map f) S).toHom) (by
      change ((p.induce S inS).map (Embedding.induce (G := G.map f) S).toHom).IsCycle
      rw [Walk.map_induce]; exact hp)
    have eq : ((w.map k).map (Embedding.map f G).toHom).edges = p.edges := by
      simp only [Walk.edges_map,List.map_map]
      have comp : Sym2.map (Embedding.map f G).toHom ∘ Sym2.map k = Sym2.map (Embedding.induce (G := G.map f) S).toHom := by
        funext e; rw [Function.comp_apply,Sym2.map_map]; exact congrArg (fun g : (G.map f).induce S →g G.map f ↦ Sym2.map g e) inc
      rw [comp, ← Walk.edges_map, Walk.map_induce]; rfl
    exact ⟨(w.map k).edges.toFinset,Or.inr ⟨_,_,hw.map (f := k) (Equiv.ofInjective f f.injective).symm.injective,rfl⟩,
      (map_walk_edges _ f).trans (congrArg List.toFinset eq)⟩

@[simp] theorem pointPiece_map_iff (f : V ↪ W) (T : Finset (Sym2 V)) :
    PointPiece (G.map f) (T.map f.sym2Map) ↔ PointPiece G T := by
  constructor
  · intro h; obtain ⟨U,hU,eq⟩ := h.exists_of_map; exact map_injective _ eq ▸ hU
  · exact fun h ↦ h.map f

private theorem map_blocks {I α β : Type*} [Fintype I] [DecidableEq α] [DecidableEq β] (f : α ↪ β) (T : I → Finset α) :
    (univ.biUnion T).map f = univ.biUnion (fun i ↦ (T i).map f) := by
  simp only [map_eq_image,biUnion_image]

private theorem mapped_edges (f : V ↪ W) (G : SimpleGraph V) [Fintype G.edgeSet] [Fintype (G.map f).edgeSet] :
    G.edgeFinset.map f.sym2Map = (G.map f).edgeFinset := by
  apply coe_injective
  rw [coe_map,coe_edgeFinset,coe_edgeFinset,edgeSet_map f G]

variable [Fintype V] [Fintype W]

/-- Transport the optimum, not just an upper bound: newly added isolates
cannot participate in any cycle or singleton. -/
@[simp] theorem q_map (G : SimpleGraph V) (f : V ↪ W) : q (G.map f) = q G := by
  classical
  let : DecidableRel (G.map f).Adj := fun _ _ ↦ Classical.propDecidable _
  apply le_antisymm
  · obtain ⟨P,sz,ok,sep,cov⟩ := exists_pointPieces G
    have cov' : univ.biUnion (fun i : P ↦ i.val) = G.edgeFinset := (attach_biUnion (f := id)).trans cov
    have h := q_le_of_pointPieces (G := G.map f) (fun i : P ↦ i.val.map f.sym2Map) (fun i ↦ (ok _ i.2).map f)
      (fun i j hij ↦ (disjoint_map _).2 (sep i.2 j.2 (fun he ↦ hij (Subtype.ext he))))
      (by rw [← map_blocks f.sym2Map (fun i : P ↦ i.val), cov']; exact mapped_edges f G)
    simpa only [Fintype.card_coe,sz] using h
  · obtain ⟨P,sz,ok,sep,cov⟩ := exists_pointPieces (G.map f)
    choose T valid eq using fun i : P ↦ (ok _ i.2).exists_of_map
    have h := q_le_of_pointPieces T valid (fun i j hij ↦ (disjoint_map f.sym2Map).1 (by
      rw [eq,eq]; exact sep i.2 j.2 (fun he ↦ hij (Subtype.ext he)))) (by
      apply Finset.map_injective f.sym2Map
      rw [map_blocks]; simp_rw [eq]; exact (attach_biUnion (f := id)).trans (cov.trans (mapped_edges f G).symm))
    simpa only [Fintype.card_coe,sz] using h

/-- Relabel a finite graph on consecutive indices without dropping its isolates. -/
def Model.ofGraph (G : SimpleGraph V) : Model :=
  ⟨Fintype.card V, G.map (Fintype.equivFin V).toEmbedding⟩

/-- The model is isomorphic to the input graph, not merely equal in size. -/
def Model.ofGraphIso (G : SimpleGraph V) : G ≃g (Model.ofGraph G).graph :=
  Iso.map (Fintype.equivFin V) G

@[simp] theorem Model.n_ofGraph (G : SimpleGraph V) : (Model.ofGraph G).n = Fintype.card V := rfl
@[simp] theorem Model.val_ofGraph (G : SimpleGraph V) : (Model.ofGraph G).val = q G := q_map ..
@[simp] theorem Model.m_ofGraph (G : SimpleGraph V) : (Model.ofGraph G).m = G.edgeFinset.card := by
  classical
  simp only [Model.m,edgeFinset_card,Set.fintypeCard_eq_ncard]
  change (G.map (Fintype.equivFin V).toEmbedding).edgeSet.ncard = G.edgeSet.ncard
  rw [edgeSet_map (Fintype.equivFin V).toEmbedding,Set.ncard_image_of_injective _
    (Fintype.equivFin V).toEmbedding.sym2Map.injective]

theorem exists_model (G : SimpleGraph V) : ∃ X : Model,
    X.n = Fintype.card V ∧ X.m = G.edgeFinset.card ∧ X.val = q G :=
  ⟨.ofGraph G,rfl,Model.m_ofGraph G,Model.val_ofGraph G⟩

end
end EG
