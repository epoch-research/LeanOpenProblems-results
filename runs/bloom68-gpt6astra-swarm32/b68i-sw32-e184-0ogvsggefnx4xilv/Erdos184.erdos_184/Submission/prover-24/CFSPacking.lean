import Submission.DFSDecomposition

/-!
# Exact partial cycle-and-edge decompositions

`Packing G` records a genuine edge partition of `G` into a residual spanning
subgraph and a finite edge-disjoint family of cycles or individual edges.
`OrderApproximation` is an explicit hypothesis, not an existence axiom.
-/

open scoped Classical

namespace CFSApproximation

open SimpleGraph

universe u v

variable {V : Type u} [Fintype V] {G G₁ G₂ : SimpleGraph V}

/-- The allowed pieces: a connected 2-regular graph, or an individual edge. -/
def Good {W : Type*} [Fintype W] (H : SimpleGraph W) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

/-- An exact partial edge decomposition, retaining the actual original edges. -/
structure Packing (G : SimpleGraph V) where
  residual : SimpleGraph V
  residual_le : residual ≤ G
  pieces : Finset G.Subgraph
  good : ∀ H ∈ pieces, Good H.coe
  pairwise : Set.PairwiseDisjoint (pieces : Set G.Subgraph) Subgraph.edgeSet
  disjoint : ∀ H ∈ pieces, Disjoint H.edgeSet residual.edgeSet
  cover : residual.edgeSet ∪ (⋃ H ∈ pieces, H.edgeSet) = G.edgeSet

/-- Uniform order-based approximate decomposition. All existence is an explicit
hypothesis. The same universe includes all vertex subtypes needed for DFS pieces. -/
def OrderApproximation (K ε : ℝ) : Prop :=
  ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
    ∃ P : Packing H,
      (P.pieces.card : ℝ) ≤ K * Fintype.card W ∧
      (P.residual.edgeFinset.card : ℝ) ≤ (Fintype.card W : ℝ) ^ (2 - ε)

/-- Change only the ambient graph of a subgraph. -/
def liftLE (h : G₁ ≤ G₂) (H : G₁.Subgraph) : G₂.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub := fun ha => h (H.adj_sub ha)
  edge_vert := H.edge_vert
  symm := H.symm

@[simp] lemma liftLE_verts (h : G₁ ≤ G₂) (H : G₁.Subgraph) :
    (liftLE h H).verts = H.verts := rfl

@[simp] lemma liftLE_coe (h : G₁ ≤ G₂) (H : G₁.Subgraph) :
    (liftLE h H).coe = H.coe := rfl

@[simp] lemma liftLE_edgeSet (h : G₁ ≤ G₂) (H : G₁.Subgraph) :
    (liftLE h H).edgeSet = H.edgeSet := rfl

lemma liftLE_injective (h : G₁ ≤ G₂) : Function.Injective (liftLE h) := by
  intro H J heq
  have hv := congrArg Subgraph.verts heq
  have ha := congrArg Subgraph.Adj heq
  ext x y
  · exact eq_iff_iff.mp (congrArg (fun s : Set V => x ∈ s) hv)
  · exact eq_iff_iff.mp (congrArg (fun r : V → V → Prop => r x y) ha)

@[simp] lemma coe_edgeFinset_card (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe]
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  rw [Set.ncard_eq_toFinset_card']
  rfl

@[simp] lemma edgeSet_ncard (H : SimpleGraph V) :
    H.edgeSet.ncard = H.edgeFinset.card := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

namespace Packing

variable (P : Packing G)

lemma mem_cover {e : Sym2 V} :
    e ∈ G.edgeSet ↔ e ∈ P.residual.edgeSet ∨ ∃ H ∈ P.pieces, e ∈ H.edgeSet := by
  rw [← P.cover]
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]

/-- The empty packing retains all edges. -/
def refl (G : SimpleGraph V) : Packing G where
  residual := G
  residual_le := le_rfl
  pieces := ∅
  good := by simp
  pairwise := by simp
  disjoint := by simp
  cover := by simp

@[simp] lemma refl_residual (G : SimpleGraph V) : (refl G).residual = G := rfl
@[simp] lemma refl_pieces (G : SimpleGraph V) : (refl G).pieces = ∅ := rfl

/-- Compose exact partial decompositions, by decomposing the remaining edges. -/
noncomputable def comp (Q : Packing P.residual) : Packing G where
  residual := Q.residual
  residual_le := Q.residual_le.trans P.residual_le
  pieces := P.pieces ∪ Q.pieces.image (liftLE P.residual_le)
  good := by
    intro H hH
    rcases Finset.mem_union.mp hH with hH | hH
    · exact P.good H hH
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hH
      exact Q.good J hJ
  pairwise := by
    intro H hH J hJ hne
    rcases Finset.mem_union.mp hH with hH | hH <;>
      rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact P.pairwise hH hJ hne
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hJ
      exact (P.disjoint H hH).mono_right J.edgeSet_subset
    · obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hH
      exact ((P.disjoint J hJ).mono_right H.edgeSet_subset).symm
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hJ
      exact Q.pairwise hA hB (fun h => hne (congrArg (liftLE P.residual_le) h))
  disjoint := by
    intro H hH
    rcases Finset.mem_union.mp hH with hH | hH
    · exact (P.disjoint H hH).mono_right (edgeSet_mono Q.residual_le)
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hH
      exact Q.disjoint J hJ
  cover := by
    ext e
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (he | ⟨H, hH, he⟩)
      · exact (edgeSet_mono (Q.residual_le.trans P.residual_le)) he
      · exact H.edgeSet_subset he
    · intro he
      rcases P.mem_cover.mp he with he | ⟨H, hH, he⟩
      · rcases Q.mem_cover.mp he with he | ⟨H, hH, he⟩
        · exact Or.inl he
        · exact Or.inr ⟨liftLE P.residual_le H,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨H, hH, rfl⟩), he⟩
      · exact Or.inr ⟨H, Finset.mem_union_left _ hH, he⟩

@[simp] lemma comp_residual (Q : Packing P.residual) :
    (P.comp Q).residual = Q.residual := rfl

lemma comp_card_le (Q : Packing P.residual) :
    (P.comp Q).pieces.card ≤ P.pieces.card + Q.pieces.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

/-- Extract a single allowed piece, leaving the complement of its edges. -/
noncomputable def single (H : G.Subgraph) (hH : Good H.coe) : Packing G where
  residual := G \ H.spanningCoe
  residual_le := sdiff_le
  pieces := {H}
  good := by simpa using hH
  pairwise := by simp
  disjoint := by
    intro J hJ
    have hJH : J = H := Finset.mem_singleton.mp hJ
    subst J
    rw [edgeSet_sdiff, H.edgeSet_spanningCoe]
    exact Set.disjoint_sdiff_right
  cover := by
    rw [edgeSet_sdiff, H.edgeSet_spanningCoe]
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    exact Set.sdiff_union_of_subset H.edgeSet_subset

@[simp] lemma single_residual (H : G.Subgraph) (hH : Good H.coe) :
    (single H hH).residual = G \ H.spanningCoe := rfl
@[simp] lemma single_card (H : G.Subgraph) (hH : Good H.coe) :
    (single H hH).pieces.card = 1 := by simp [single]

lemma single_edge_count (H : G.Subgraph) (hH : Good H.coe) :
    (single H hH).residual.edgeFinset.card + H.coe.edgeFinset.card =
      G.edgeFinset.card := by
  have hsub : H.spanningCoe.edgeSet ⊆ G.edgeSet := edgeSet_mono H.spanningCoe_le
  rw [← edgeSet_ncard, coe_edgeFinset_card, ← edgeSet_ncard]
  change (G \ H.spanningCoe).edgeSet.ncard + H.edgeSet.ncard = G.edgeSet.ncard
  rw [edgeSet_sdiff, H.edgeSet_spanningCoe]
  exact Set.ncard_sdiff_add_ncard_of_subset H.edgeSet_subset

end Packing

end CFSApproximation
