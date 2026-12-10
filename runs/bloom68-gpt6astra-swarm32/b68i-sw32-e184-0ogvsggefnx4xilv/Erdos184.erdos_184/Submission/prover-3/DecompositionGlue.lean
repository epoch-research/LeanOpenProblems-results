import Submission.ParityForest
import Submission.EdgeDecomposition

/-! Lifting and combining edge decompositions, and a parity-forest reduction. -/

open scoped Classical

namespace SimpleGraph

variable {V : Type*} {G G₁ G₂ : SimpleGraph V}

namespace Subgraph

/-- Regard a subgraph as a subgraph of a larger ambient graph, keeping the vertex set. -/
def liftLE (h : G₁ ≤ G₂) (H : G₁.Subgraph) : G₂.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub := fun ha => h (H.adj_sub ha)
  edge_vert := H.edge_vert
  symm := H.symm

@[simp] theorem liftLE_verts (h : G₁ ≤ G₂) (H : G₁.Subgraph) :
    (H.liftLE h).verts = H.verts := rfl

@[simp] theorem liftLE_coe (h : G₁ ≤ G₂) (H : G₁.Subgraph) :
    (H.liftLE h).coe = H.coe := rfl

@[simp] theorem liftLE_edgeSet (h : G₁ ≤ G₂) (H : G₁.Subgraph) :
    (H.liftLE h).edgeSet = H.edgeSet := rfl

theorem liftLE_injective (h : G₁ ≤ G₂) : Function.Injective (liftLE h) := by
  intro H K heq
  have hv := congrArg Subgraph.verts heq
  have ha := congrArg Subgraph.Adj heq
  ext x y
  · exact eq_iff_iff.mp (congrArg (fun s : Set V => x ∈ s) hv)
  · exact eq_iff_iff.mp (congrArg (fun r : V → V → Prop => r x y) ha)

end Subgraph

/-- Lift decompositions of two edge-disjoint spanning subgraphs into a common
ambient graph and take their union. -/
theorem isDecomposition_liftLE_union
    (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G) (hdisj : Disjoint G₁ G₂) (hcover : G₁ ⊔ G₂ = G)
    {D₁ : Finset G₁.Subgraph} {D₂ : Finset G₂.Subgraph}
    (hD₁ : IsDecomposition G₁ D₁) (hD₂ : IsDecomposition G₂ D₂) :
    IsDecomposition G
      (D₁.image (Subgraph.liftLE h₁) ∪ D₂.image (Subgraph.liftLE h₂)) := by
  classical
  constructor
  · intro H hH K hK hne
    rcases Finset.mem_union.mp hH with hH | hH <;>
      rcases Finset.mem_union.mp hK with hK | hK
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hK
      exact hD₁.1 hA hB (fun heq => hne (congrArg (Subgraph.liftLE h₁) heq))
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hK
      exact (disjoint_edgeSet.mpr hdisj).mono A.edgeSet_subset B.edgeSet_subset
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hK
      exact (disjoint_edgeSet.mpr hdisj.symm).mono A.edgeSet_subset B.edgeSet_subset
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hK
      exact hD₂.1 hA hB (fun heq => hne (congrArg (Subgraph.liftLE h₂) heq))
  · ext e
    constructor
    · intro he
      obtain ⟨H, hH, heH⟩ := Set.mem_iUnion₂.mp he
      exact H.edgeSet_subset heH
    · intro he
      have he' : e ∈ G₁.edgeSet ∪ G₂.edgeSet := by
        simpa only [← edgeSet_sup, hcover] using he
      rcases he' with he₁ | he₂
      · rw [← hD₁.2] at he₁
        obtain ⟨H, hH, heH⟩ := Set.mem_iUnion₂.mp he₁
        refine Set.mem_iUnion₂.mpr ⟨H.liftLE h₁, ?_, heH⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨H, hH, rfl⟩)
      · rw [← hD₂.2] at he₂
        obtain ⟨H, hH, heH⟩ := Set.mem_iUnion₂.mp he₂
        refine Set.mem_iUnion₂.mpr ⟨H.liftLE h₂, ?_, heH⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨H, hH, rfl⟩)

/-- A linear decomposition bound for even-degree graphs extends to all graphs,
with one additional piece per vertex, provided singleton edges are permitted. -/
theorem exists_decomposition_of_even_degree_bound [Fintype V]
    (P : (s : Set V) → SimpleGraph s → Prop) (k : ℕ)
    (hsingle : ∀ (s : Set V) (K : SimpleGraph s), K.edgeFinset.card = 1 → P s K)
    (heven : ∀ (K : SimpleGraph V), (∀ v, Even (K.degree v)) →
      ∃ D : Finset K.Subgraph, (∀ H ∈ D, P H.verts H.coe) ∧
        IsDecomposition K D ∧ D.card ≤ k * Fintype.card V)
    (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, P H.verts H.coe) ∧
      IsDecomposition G D ∧ D.card ≤ (k + 1) * Fintype.card V := by
  classical
  obtain ⟨F, hFG, hFA, hFE, hFc⟩ := G.exists_isAcyclic_even_sdiff
  obtain ⟨DF, hDFp, hDFd, hDFc⟩ := F.exists_singleton_edge_decomposition
  have hFE' : ∀ v, Even ((G \ F).degree v) := by
    simpa only [degree, neighborFinset, Set.toFinset_card,
      ← Nat.card_eq_fintype_card] using hFE
  obtain ⟨DE, hDEp, hDEd, hDEc⟩ := heven (G \ F) (by
    simpa only [degree, neighborFinset, Set.toFinset_card,
      ← Nat.card_eq_fintype_card] using hFE')
  let D : Finset G.Subgraph :=
    DF.image (Subgraph.liftLE hFG) ∪ DE.image (Subgraph.liftLE sdiff_le)
  have hdisj : Disjoint F (G \ F) := by
    apply disjoint_left.mpr
    intro x y hf hgf
    exact hgf.2 hf
  have hcover : F ⊔ (G \ F) = G := by
    ext x y
    simp only [sup_adj, sdiff_adj]
    constructor
    · rintro (h | h)
      · exact hFG h
      · exact h.1
    · intro h
      by_cases hf : F.Adj x y
      · exact Or.inl hf
      · exact Or.inr ⟨h, hf⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hH | hH
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hH
      exact hsingle K.verts K.coe (hDFp K hK)
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hH
      exact hDEp K hK
  · exact isDecomposition_liftLE_union hFG sdiff_le hdisj hcover hDFd hDEd
  · have hDcard : D.card ≤ DF.card + DE.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le) (Finset.card_image_le))
    have hDFn : DF.card ≤ Fintype.card V := by
      rw [hDFc]
      exact hFc.trans (Nat.sub_le _ _)
    calc
      D.card ≤ DF.card + DE.card := hDcard
      _ ≤ Fintype.card V + k * Fintype.card V := Nat.add_le_add hDFn hDEc
      _ = (k + 1) * Fintype.card V := by ring

end SimpleGraph
