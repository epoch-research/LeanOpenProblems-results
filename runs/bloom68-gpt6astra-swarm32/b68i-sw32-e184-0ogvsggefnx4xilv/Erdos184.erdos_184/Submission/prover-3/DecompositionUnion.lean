import FormalConjecturesUtil

/-! Transport and union of decompositions of edge-disjoint spanning subgraphs. -/
open scoped Classical
namespace SimpleGraph
variable {V : Type*} {G G₁ G₂ : SimpleGraph V}

def Subgraph.promote (h : G₁ ≤ G) (K : G₁.Subgraph) : G.Subgraph where
  verts := K.verts
  Adj := K.Adj
  adj_sub e := h (K.adj_sub e)
  edge_vert := K.edge_vert
  symm := K.symm

@[simp] theorem Subgraph.promote_verts (h : G₁ ≤ G) (K : G₁.Subgraph) :
    (K.promote h).verts = K.verts := rfl
@[simp] theorem Subgraph.promote_coe (h : G₁ ≤ G) (K : G₁.Subgraph) :
    (K.promote h).coe = K.coe := rfl
@[simp] theorem Subgraph.promote_edgeSet (h : G₁ ≤ G) (K : G₁.Subgraph) :
    (K.promote h).edgeSet = K.edgeSet := rfl

theorem Subgraph.promote_injective (h : G₁ ≤ G) :
    Function.Injective (Subgraph.promote h) := by
  intro K L hKL
  ext
  · exact congrArg Subgraph.verts hKL ▸ Iff.rfl
  · exact congrArg Subgraph.Adj hKL ▸ Iff.rfl

noncomputable def promoteDecomposition (h : G₁ ≤ G) (D : Finset G₁.Subgraph) :
    Finset G.Subgraph := D.image (Subgraph.promote h)

@[simp] theorem promoteDecomposition_card (h : G₁ ≤ G) (D : Finset G₁.Subgraph) :
    (promoteDecomposition h D).card = D.card :=
  Finset.card_image_of_injective _ (Subgraph.promote_injective h)

@[simp] theorem mem_promoteDecomposition (h : G₁ ≤ G) (D : Finset G₁.Subgraph)
    (K : G.Subgraph) :
    K ∈ promoteDecomposition h D ↔ ∃ L ∈ D, L.promote h = K := by
  simp [promoteDecomposition]

theorem IsDecomposition.promote_pairwiseDisjoint {D : Finset G₁.Subgraph}
    (hD : IsDecomposition G₁ D) (h : G₁ ≤ G) :
    Set.PairwiseDisjoint (promoteDecomposition h D : Set G.Subgraph) Subgraph.edgeSet := by
  intro K hK L hL hne
  obtain ⟨K', hK', rfl⟩ := (mem_promoteDecomposition h D K).mp hK
  obtain ⟨L', hL', rfl⟩ := (mem_promoteDecomposition h D L).mp hL
  exact hD.1 hK' hL' (fun hKL => hne (congrArg (Subgraph.promote h) hKL))

theorem IsDecomposition.promote_iUnion {D : Finset G₁.Subgraph}
    (hD : IsDecomposition G₁ D) (h : G₁ ≤ G) :
    (⋃ K ∈ promoteDecomposition h D, K.edgeSet) = G₁.edgeSet := by
  rw [← hD.2]
  ext e
  simp [promoteDecomposition]

theorem IsDecomposition.promote_union {D₁ : Finset G₁.Subgraph}
    {D₂ : Finset G₂.Subgraph} (hD₁ : IsDecomposition G₁ D₁)
    (hD₂ : IsDecomposition G₂ D₂) (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G)
    (hd : Disjoint G₁ G₂) (hu : G₁ ⊔ G₂ = G) :
    IsDecomposition G (promoteDecomposition h₁ D₁ ∪ promoteDecomposition h₂ D₂) := by
  constructor
  · intro K hK L hL hne
    rcases Finset.mem_union.mp hK with hK | hK <;>
      rcases Finset.mem_union.mp hL with hL | hL
    · exact hD₁.promote_pairwiseDisjoint h₁ hK hL hne
    · obtain ⟨K', hK', rfl⟩ := (mem_promoteDecomposition h₁ D₁ K).mp hK
      obtain ⟨L', hL', rfl⟩ := (mem_promoteDecomposition h₂ D₂ L).mp hL
      exact (disjoint_edgeSet.mpr hd).mono K'.edgeSet_subset L'.edgeSet_subset
    · obtain ⟨K', hK', rfl⟩ := (mem_promoteDecomposition h₂ D₂ K).mp hK
      obtain ⟨L', hL', rfl⟩ := (mem_promoteDecomposition h₁ D₁ L).mp hL
      exact (disjoint_edgeSet.mpr hd.symm).mono K'.edgeSet_subset L'.edgeSet_subset
    · exact hD₂.promote_pairwiseDisjoint h₂ hK hL hne
  · calc
      (⋃ K ∈ promoteDecomposition h₁ D₁ ∪ promoteDecomposition h₂ D₂, K.edgeSet) =
          (⋃ K ∈ promoteDecomposition h₁ D₁, K.edgeSet) ∪
            (⋃ K ∈ promoteDecomposition h₂ D₂, K.edgeSet) := by
              ext e
              simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_union]
              aesop
      _ = G₁.edgeSet ∪ G₂.edgeSet := by rw [hD₁.promote_iUnion, hD₂.promote_iUnion]
      _ = G.edgeSet := by rw [← edgeSet_sup, hu]
end SimpleGraph

/- Compiled by prover-19 with lake env lean Submission/DecompositionUnion.lean.
Subgraph.promote leaves verts/Adj unchanged, so coerced graph is definitionally identical
and arbitrary piece properties carry over without graph isomorphisms. -/
