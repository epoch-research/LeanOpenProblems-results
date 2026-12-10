import Submission.CFSPacking

/-!
# Gluing exact partial decompositions across an edge partition

Vertex subtypes are flattened injectively. The residual is the union of the
actual local residual edge sets, and both paid counts and residual edge counts
are bounded by the sums of the corresponding local counts.
-/

open scoped Classical

set_option maxHeartbeats 800000

namespace CFSApproximation

open SimpleGraph

universe u v

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

lemma Good.of_iso {W : Type v} [Fintype W] {A : SimpleGraph V} {B : SimpleGraph W}
    (e : A ≃g B) (h : Good A) : Good B := by
  rcases h with ⟨hc, hr⟩ | he
  · left
    refine ⟨e.connected_iff.mp hc, ?_⟩
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [e.degree_eq]
    exact hr v
  · right
    rw [← e.card_edgeFinset_eq]
    exact he

/-- Flattening a subgraph of a subgraph does not identify distinct vertices. -/
noncomputable def flattenIso {H : G.Subgraph} (J : H.coe.Subgraph) :
    J.coe ≃g (Subgraph.coeSubgraph J).coe where
  toEquiv := Equiv.Set.image Subtype.val J.verts Subtype.val_injective
  map_rel_iff' := by
    intro x y
    change (Subgraph.coeSubgraph J).Adj (x.val : V) (y.val : V) ↔ J.Adj x.val y.val
    rw [Subgraph.coeSubgraph_adj]
    constructor
    · rintro ⟨hx, hy, h⟩
      exact h
    · intro h
      exact ⟨x.val.property, y.val.property, h⟩

lemma good_flatten {H : G.Subgraph} {J : H.coe.Subgraph} (hJ : Good J.coe) :
    Good (Subgraph.coeSubgraph J).coe := hJ.of_iso (flattenIso J)

lemma flatten_edgeSet {H : G.Subgraph} (J : H.coe.Subgraph) :
    (Subgraph.coeSubgraph J).edgeSet = Sym2.map (Subtype.val : H.verts → V) '' J.edgeSet :=
  Subgraph.edgeSet_map H.hom J

lemma flatten_edgeSet_subset {H : G.Subgraph} (J : H.coe.Subgraph) :
    (Subgraph.coeSubgraph J).edgeSet ⊆ H.edgeSet :=
  Subgraph.edgeSet_mono (Subgraph.coeSubgraph_le J)

/-- Embed a local spanning residual into the original ambient vertex type. -/
def residualLift {H : G.Subgraph} (P : Packing H.coe) : SimpleGraph V :=
  P.residual.spanningCoe

lemma residualLift_edgeSet {H : G.Subgraph} (P : Packing H.coe) :
    (residualLift P).edgeSet =
      Sym2.map (Subtype.val : H.verts → V) '' P.residual.edgeSet :=
  SimpleGraph.edgeSet_map (Function.Embedding.subtype H.verts) P.residual

lemma residualLift_le {H : G.Subgraph} (P : Packing H.coe) :
    residualLift P ≤ H.spanningCoe := by
  have hm := SimpleGraph.map_monotone (Subtype.val : H.verts → V) P.residual_le
  change P.residual.spanningCoe ≤ H.coe.spanningCoe at hm
  simpa only [residualLift, Subgraph.spanningCoe_coe] using hm

lemma residualLift_edgeSet_subset {H : G.Subgraph} (P : Packing H.coe) :
    (residualLift P).edgeSet ⊆ H.edgeSet := by
  simpa only [Subgraph.edgeSet_spanningCoe] using edgeSet_mono (residualLift_le P)

lemma residualLift_edge_count {H : G.Subgraph} (P : Packing H.coe) :
    (residualLift P).edgeSet.ncard = P.residual.edgeSet.ncard := by
  rw [residualLift_edgeSet,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

lemma local_cover {H : G.Subgraph} (P : Packing H.coe) :
    (residualLift P).edgeSet ∪
      (⋃ J ∈ P.pieces, (Subgraph.coeSubgraph J).edgeSet) = H.edgeSet := by
  rw [residualLift_edgeSet]
  simp only [flatten_edgeSet, ← Set.image_iUnion, ← Set.image_union, P.cover,
    H.image_coe_edgeSet_coe]

lemma local_pairwise {H : G.Subgraph} (P : Packing H.coe) :
    Set.PairwiseDisjoint
      (P.pieces.image Subgraph.coeSubgraph : Set G.Subgraph) Subgraph.edgeSet := by
  intro A hA B hB hne
  obtain ⟨A, hAi, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B, hBi, rfl⟩ := Finset.mem_image.mp hB
  change Disjoint (Subgraph.coeSubgraph A).edgeSet (Subgraph.coeSubgraph B).edgeSet
  rw [flatten_edgeSet, flatten_edgeSet]
  apply Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective)
  exact P.pairwise hAi hBi (fun h => hne (congrArg Subgraph.coeSubgraph h))

lemma local_disjoint {H : G.Subgraph} (P : Packing H.coe) {J : H.coe.Subgraph}
    (hJ : J ∈ P.pieces) :
    Disjoint (Subgraph.coeSubgraph J).edgeSet (residualLift P).edgeSet := by
  rw [flatten_edgeSet, residualLift_edgeSet]
  exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective)
    (P.disjoint J hJ)

namespace Packing

/-- Glue local partial decompositions along any exact edge decomposition.
The local vertex sets may overlap arbitrarily. -/
noncomputable def glue (D : Finset G.Subgraph) (hD : IsDecomposition G D)
    (P : (H : G.Subgraph) → Packing H.coe) : Packing G where
  residual := ⨆ H ∈ D, residualLift (P H)
  residual_le := iSup_le fun H => iSup_le fun _ =>
    (residualLift_le (P H)).trans H.spanningCoe_le
  pieces := D.biUnion fun H => (P H).pieces.image Subgraph.coeSubgraph
  good := by
    intro A hA
    obtain ⟨H, _, hA⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hA
    exact good_flatten ((P H).good J hJ)
  pairwise := by
    intro A hA B hB hne
    obtain ⟨H, hHD, hAH⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨J, hJD, hBJ⟩ := Finset.mem_biUnion.mp hB
    by_cases hHJ : H = J
    · subst J
      exact local_pairwise (P H) hAH hBJ hne
    · obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hAH
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hBJ
      exact (hD.1 hHD hJD hHJ).mono (flatten_edgeSet_subset A) (flatten_edgeSet_subset B)
  disjoint := by
    intro A hA
    obtain ⟨H, hHD, hAH⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨A, hAP, rfl⟩ := Finset.mem_image.mp hAH
    apply Set.disjoint_left.mpr
    intro e heA heR
    simp only [edgeSet_iSup, Set.mem_iUnion] at heR
    obtain ⟨J, hJD, heJ⟩ := heR
    by_cases hHJ : H = J
    · subst J
      exact Set.disjoint_left.mp (local_disjoint (P H) hAP) heA heJ
    · exact Set.disjoint_left.mp (hD.1 hHD hJD hHJ)
        (flatten_edgeSet_subset A heA) (residualLift_edgeSet_subset (P J) heJ)
  cover := by
    ext e
    constructor
    · rintro (heR | heA)
      · simp only [edgeSet_iSup, Set.mem_iUnion] at heR
        obtain ⟨H, _, heH⟩ := heR
        exact H.edgeSet_subset (residualLift_edgeSet_subset (P H) heH)
      · obtain ⟨A, _, heA⟩ := Set.mem_iUnion₂.mp heA
        exact A.edgeSet_subset heA
    · intro he
      rw [← hD.2] at he
      obtain ⟨H, hHD, heH⟩ := Set.mem_iUnion₂.mp he
      rw [← local_cover (P H)] at heH
      rcases heH with heR | heP
      · left
        simp only [edgeSet_iSup, Set.mem_iUnion]
        exact ⟨H, hHD, heR⟩
      · right
        obtain ⟨J, hJ, heJ⟩ := Set.mem_iUnion₂.mp heP
        exact Set.mem_iUnion₂.mpr ⟨Subgraph.coeSubgraph J,
          Finset.mem_biUnion.mpr ⟨H, hHD, Finset.mem_image.mpr ⟨J, hJ, rfl⟩⟩, heJ⟩

lemma glue_card_le (D : Finset G.Subgraph) (hD : IsDecomposition G D)
    (P : (H : G.Subgraph) → Packing H.coe) :
    (glue D hD P).pieces.card ≤ ∑ H ∈ D, (P H).pieces.card := by
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

lemma glue_residual_ncard_le (D : Finset G.Subgraph) (hD : IsDecomposition G D)
    (P : (H : G.Subgraph) → Packing H.coe) :
    (glue D hD P).residual.edgeSet.ncard ≤ ∑ H ∈ D, (P H).residual.edgeSet.ncard := by
  change (⨆ H ∈ D, residualLift (P H)).edgeSet.ncard ≤ _
  simp only [edgeSet_iSup]
  calc
    (⋃ H ∈ D, (residualLift (P H)).edgeSet).ncard
      ≤ ∑ H ∈ D, (residualLift (P H)).edgeSet.ncard := D.set_ncard_biUnion_le _
    _ = ∑ H ∈ D, (P H).residual.edgeSet.ncard := by
      apply Finset.sum_congr rfl
      intro H _
      exact residualLift_edge_count (P H)

lemma glue_residual_card_le (D : Finset G.Subgraph) (hD : IsDecomposition G D)
    (P : (H : G.Subgraph) → Packing H.coe) :
    (glue D hD P).residual.edgeFinset.card ≤ ∑ H ∈ D, (P H).residual.edgeFinset.card := by
  simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using glue_residual_ncard_le D hD P

end Packing

end CFSApproximation
