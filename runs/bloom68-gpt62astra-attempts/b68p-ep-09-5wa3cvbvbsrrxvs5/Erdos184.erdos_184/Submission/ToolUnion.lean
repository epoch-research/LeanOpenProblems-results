import Submission.ToolTransport
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! Unlike edge-disjoint graphs whose vertices overlap, vertex-disjoint graphs
cannot share a cycle part. Their minimum costs therefore add exactly. -/
namespace EG
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} {F K L : SimpleGraph V}

private theorem walk_stays {x y : V} (p : F.Walk x y)
    (step : ∀ {a b}, a ∈ K.support → F.Adj a b → K.Adj a b) (hx : x ∈ K.support) :
    ∀ e ∈ p.edges, e ∈ K.edgeSet := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have ed := step hx h
    intro e he; rcases List.mem_cons.mp he with rfl | ht
    · exact ed
    · exact ih ed.mem_support_right _ ht

private theorem block_on_one_side {T : Finset (Sym2 V)} (h : PointPiece (K ⊔ L) T)
    (sep : Disjoint K.support L.support) : (↑T ⊆ K.edgeSet) ∨ (↑T ⊆ L.edgeSet) := by
  rcases h with ⟨e,he,rfl⟩ | ⟨v,p,hp,rfl⟩
  · rwa [coe_singleton,Set.singleton_subset_iff,Set.singleton_subset_iff, ← Set.mem_union, ← edgeSet_sup]
  · have stepK {a b} (ha : a ∈ K.support) (h : (K ⊔ L).Adj a b) : K.Adj a b :=
      h.elim id fun hL ↦ (Set.disjoint_left.mp sep ha hL.mem_support_left).elim
    have stepL {a b} (ha : a ∈ L.support) (h : (K ⊔ L).Adj a b) : L.Adj a b :=
      h.elim (fun hK ↦ (Set.disjoint_left.mp sep hK.mem_support_left ha).elim) id
    rcases p.adj_snd hp.not_nil with hK | hL
    · exact Or.inl fun e he ↦ walk_stays p stepK hK.mem_support_left e (List.mem_toFinset.mp he)
    · exact Or.inr fun e he ↦ walk_stays p stepL hL.mem_support_left e (List.mem_toFinset.mp he)

variable [Fintype V]

/-- If the supports (not just the edges) are disjoint, no optimal part can
straddle the join. Vertices outside both supports do not affect the proof. -/
theorem q_add_of_disjoint_support (sep : Disjoint K.support L.support) : q (K ⊔ L) = q K + q L := by
  classical
  let : Fintype (K ⊔ L).edgeSet := @fintypeEdgeSet _ _ _ (fun _ _ ↦ Classical.propDecidable _)
  have hd := disjoint_of_disjoint_support L sep
  refine (q_add hd).antisymm ?_
  obtain ⟨P,sz,ok,dis,cov⟩ := exists_pointPieces (K ⊔ L)
  let left (T : Finset (Sym2 V)) := (↑T : Set _) ⊆ K.edgeSet
  have right {T} (hT : T ∈ P) (hn : ¬left T) := (block_on_one_side (ok T hT) sep).resolve_left hn
  have pay (A B : SimpleGraph V) (hAB : Disjoint A B) (sub : A ≤ K ⊔ L)
      (f : Finset (Sym2 V) → Prop) (yes : ∀ T ∈ P, f T → ↑T ⊆ A.edgeSet)
      (no : ∀ T ∈ P, ¬f T → ↑T ⊆ B.edgeSet) : q A ≤ (P.filter f).card := by
    apply q_le_iff_pointPieces.mpr
    refine ⟨_,le_rfl,fun T hT ↦ (ok _ (filter_subset _ _ hT)).transfer (yes _ (mem_filter.mp hT).1 (mem_filter.mp hT).2),
      dis.subset (filter_subset ..),?_⟩
    ext e; constructor
    · intro he; obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
      exact mem_edgeFinset.mpr (yes _ (mem_filter.mp hT).1 (mem_filter.mp hT).2 he)
    · intro he
      have hx : e ∈ P.biUnion id := by rw [cov,mem_edgeFinset]; exact edgeSet_mono sub (mem_edgeFinset.mp he)
      obtain ⟨T,hT,heT⟩ := mem_biUnion.mp hx
      have hf : f T := by_contra fun hn ↦ Set.disjoint_left.mp (disjoint_edgeSet.mpr hAB)
        (mem_edgeFinset.mp he) (no T hT hn heT)
      exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hT,hf⟩,heT⟩
  have hK := pay K L hd le_sup_left left (fun _ _ h ↦ h) (fun _ ↦ right)
  have hL := pay L K hd.symm le_sup_right (fun T ↦ ¬left T) (fun _ ↦ right) (fun _ _ ↦ not_not.mp)
  exact (Nat.add_le_add hK hL).trans_eq ((@card_filter_add_card_filter_not _ P left (fun T ↦ Classical.propDecidable _) (fun T ↦ Classical.propDecidable _)).trans sz)

/-- Exact additivity for the graph disjoint union on a sum of vertex types. -/
@[simp] theorem q_sum {W : Type*} [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    q (G ⊕g H) = q G + q H := by
  let l : V ↪ V ⊕ W := Function.Embedding.inl
  let r : W ↪ V ⊕ W := Function.Embedding.inr
  have eq : G ⊕g H = G.map l ⊔ H.map r := by
    ext (a|a) (b|b) <;> simp [map_adj,l,r]
  have hd : Disjoint (G.map l).support (H.map r).support := by
    rw [support_map l G,support_map r H]; exact Set.disjoint_image_inl_image_inr
  rw [eq,q_add_of_disjoint_support hd,q_map G l,q_map H r]

end
end EG
