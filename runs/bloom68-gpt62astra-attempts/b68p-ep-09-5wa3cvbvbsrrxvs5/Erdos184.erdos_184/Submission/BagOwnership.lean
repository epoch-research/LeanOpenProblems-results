import Submission.BagSeparator

/-! Relabel an edge owner on just its recorded vertex set, without identifying
any vertices. The rest graph is the exact relative edge complement, not an
induced graph on a second overlapping bag. -/
namespace EG.Bags
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V W : Type*}

/-- Push an exact decomposition along a vertex injection covering the target
edges. Extra isolated points in the target do not affect this inequality. -/
private theorem push_cost [Fintype V] [Fintype W] {K : SimpleGraph V} {G : SimpleGraph W}
    (f : K →g G) (hf : Function.Injective f)
    (cover : ∀ e ∈ G.edgeSet, ∃ d ∈ K.edgeSet, Sym2.map f d = e) : q G ≤ q K := by
  classical
  obtain ⟨D,hpieces,hd,hsize⟩ := fits_q K
  refine q_le_of_fits ⟨D.image (Subgraph.map f), ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hT
    apply (Audit184.piece_iff_ambient_cycle_or_edge _).2
    rcases (Audit184.piece_iff_ambient_cycle_or_edge H).1 (hpieces H hH) with
      ⟨u,p,hp,rfl⟩ | ⟨e,he⟩
    · exact Or.inl ⟨f u, p.map f, hp.map hf, Walk.toSubgraph_map f p⟩
    · exact Or.inr ⟨Sym2.map f e, by simp [Subgraph.edgeSet_map, he]⟩
  · apply (Audit184.decomposition_iff_unique _).2
    intro e he
    obtain ⟨d,hdK,rfl⟩ := cover e he
    obtain ⟨H,⟨hH,hdH⟩,uniq⟩ := (Audit184.decomposition_iff_unique _).1 hd d hdK
    refine ⟨H.map f, ⟨mem_image_of_mem _ hH, ?_⟩, ?_⟩
    · rw [Subgraph.edgeSet_map]
      exact Set.mem_image_of_mem _ hdH
    · rintro T ⟨hT,heT⟩
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hT
      obtain ⟨e',he',heq⟩ := Subgraph.edgeSet_map f P ▸ heT
      have h : e' = d := Sym2.map.injective hf heq
      exact congrArg (Subgraph.map f) (uniq P ⟨hP,h ▸ he'⟩)
  · exact (show ((D.image (Subgraph.map f)).card : ℝ) ≤ D.card by exact_mod_cast card_image_le).trans hsize

private def index (S : Finset V) : Fin S.card ↪ V :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ S))

private theorem index_hits {S : Finset V} {x : V} (hx : x ∈ S) : ∃ i, index S i = x := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  exact ⟨e ⟨x,hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩

/-- Only an injective enumeration is used within a bag. -/
private def onSet (G : SimpleGraph V) (S : Finset V) : Model :=
  ⟨S.card, G.comap (index S)⟩

private theorem cost_onSet [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hs : G.support ⊆ (S : Set V)) : q G ≤ (onSet G S).val := by
  classical
  let f := Hom.comap (index S) G
  apply push_cost f (index S).injective
  intro e
  induction e using Sym2.ind with
  | h x y =>
    intro hxy
    change G.Adj x y at hxy
    obtain ⟨i,hi⟩ := index_hits (hs hxy.mem_support_left)
    obtain ⟨j,hj⟩ := index_hits (hs hxy.mem_support_right)
    refine ⟨s(i,j), ?_, ?_⟩
    · change G.Adj (index S i) (index S j)
      rwa [hi,hj]
    · change s(index S i, index S j) = s(x,y)
      rw [hi,hj]

private theorem short_of_hom {K : SimpleGraph V} {G : SimpleGraph W} {t : ℕ}
    (h : ShortCycles G t) (f : K →g G) (hf : Function.Injective f) : ShortCycles K t := by
  intro v p hp
  simpa using h (f v) (p.map f) (hp.map hf)

private def incident (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm.symm := fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := fun _ h ↦ h.1.ne rfl

/-- Assign to `Y` exactly the edges incident with `S` and to `Z` the
complement. The separator list `B` is *not* a second owner of its internal edges. -/
theorem own (X : Model) (S B : Finset (Fin X.n)) {t : ℕ} (hc : ShortCycles X.graph t)
    (hB : ∀ x ∈ S, ∀ y, X.graph.Adj x y → y ∉ S → y ∈ B) :
    ∃ Y Z : Model, Y.n ≤ S.card+B.card ∧ Z.n + S.card = X.n ∧
      X.val ≤ Y.val + Z.val ∧ ShortCycles Z.graph t := by
  classical
  let K := incident X.graph S
  let R := X.graph \ K
  let A := S ∪ B
  let T := univ \ S
  have hK : K ≤ X.graph := fun _ _ h ↦ h.1
  have hKA : K.support ⊆ (A : Set (Fin X.n)) := by
    rintro x ⟨y,hxy⟩
    change X.graph.Adj x y ∧ (x ∈ S ∨ y ∈ S) at hxy
    by_cases hx : x ∈ S
    · exact mem_union_left _ hx
    · exact mem_union_right _ (hB y (hxy.2.resolve_left hx) x hxy.1.symm hx)
  have hRT : R.support ⊆ (T : Set (Fin X.n)) := by
    rintro x ⟨y,hxy⟩
    exact mem_sdiff.mpr ⟨mem_univ _, fun hx ↦ hxy.2 ⟨hxy.1,Or.inl hx⟩⟩
  have hRC : ShortCycles R t := short_of_hom hc (Hom.ofLE sdiff_le) Function.injective_id
  refine ⟨onSet K A, onSet R T, card_union_le _ _, ?_,
    (q_split hK).trans (add_le_add (cost_onSet K A hKA) (cost_onSet R T hRT)),
    short_of_hom hRC (Hom.comap (index T) R) (index T).injective⟩
  change (univ \ S).card + S.card = X.n
  simpa using card_sdiff_add_card_eq_card (subset_univ S)

end
end EG.Bags
