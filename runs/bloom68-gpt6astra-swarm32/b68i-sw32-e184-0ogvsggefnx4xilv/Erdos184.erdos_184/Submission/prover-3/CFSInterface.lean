import Submission.CFSPacking

/-! Adapters between the two explicit approximate-decomposition interfaces. -/

open scoped Classical

namespace CFSApproximation

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

namespace Packing

variable (P : Packing G)

/-- The paid pieces cover exactly the original edges outside the residual. -/
lemma pieces_edgeSet :
    (⋃ H ∈ P.pieces, H.edgeSet) = G.edgeSet \ P.residual.edgeSet := by
  ext e
  constructor
  · intro he
    obtain ⟨H, hH, heH⟩ := Set.mem_iUnion₂.mp he
    refine ⟨H.edgeSet_subset heH, ?_⟩
    exact fun heR => Set.disjoint_left.mp (P.disjoint H hH) heH heR
  · rintro ⟨he, heR⟩
    rcases P.mem_cover.mp he with he | ⟨H, hH, heH⟩
    · exact (heR he).elim
    · exact Set.mem_iUnion₂.mpr ⟨H, hH, heH⟩

/-- Expose exactly the cycle/single-edge predicate, normalizing finite-card
instances introduced by subtype coercions. -/
lemma good_piece (H : G.Subgraph) (hH : H ∈ P.pieces) :
    (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1 := by
  have h := P.good H hH
  simp only [Good, IsRegularOfDegree, degree, neighborFinset, Set.toFinset_card,
    edgeFinset_card, ← Nat.card_eq_fintype_card] at h ⊢
  exact h

/-- A packing whose residual has no edges is an exact decomposition. -/
lemma isDecomposition_of_residual_eq_bot (hR : P.residual = ⊥) :
    IsDecomposition G P.pieces := by
  refine ⟨P.pairwise, ?_⟩
  simpa only [hR, edgeSet_bot, Set.empty_union] using P.cover

/-- Build the packing interface from an exact decomposition of `G \ R`.
This adapter is useful when the order-approximation proof naturally produces
subgraphs of the complement rather than subgraphs of the original graph. -/
noncomputable def of_sdiff_decomposition (R : SimpleGraph V) (hR : R ≤ G)
    (D : Finset (G \ R).Subgraph) (hgood : ∀ H ∈ D, Good H.coe)
    (hD : IsDecomposition (G \ R) D) : Packing G where
  residual := R
  residual_le := hR
  pieces := D.image (liftLE sdiff_le)
  good := by
    intro H hH
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hH
    exact hgood J hJ
  pairwise := by
    intro H hH J hJ hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hJ
    exact hD.1 hA hB (fun h => hne (congrArg (liftLE sdiff_le) h))
  disjoint := by
    intro H hH
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hH
    apply Set.disjoint_left.mpr
    intro e heJ heR
    have he := J.edgeSet_subset heJ
    rw [edgeSet_sdiff] at he
    exact he.2 heR
  cover := by
    ext e
    constructor
    · rintro (heR | heD)
      · exact edgeSet_mono hR heR
      · obtain ⟨H, _, heH⟩ := Set.mem_iUnion₂.mp heD
        exact H.edgeSet_subset heH
    · intro he
      by_cases heR : e ∈ R.edgeSet
      · exact Or.inl heR
      · right
        have heD : e ∈ (G \ R).edgeSet := by
          rw [edgeSet_sdiff]
          exact ⟨he, heR⟩
        rw [← hD.2] at heD
        obtain ⟨H, hH, heH⟩ := Set.mem_iUnion₂.mp heD
        exact Set.mem_iUnion₂.mpr ⟨liftLE sdiff_le H,
          Finset.mem_image.mpr ⟨H, hH, rfl⟩, heH⟩

@[simp] lemma of_sdiff_decomposition_residual (R : SimpleGraph V) (hR : R ≤ G)
    (D : Finset (G \ R).Subgraph) (hgood : ∀ H ∈ D, Good H.coe)
    (hD : IsDecomposition (G \ R) D) :
    (of_sdiff_decomposition R hR D hgood hD).residual = R := rfl

lemma of_sdiff_decomposition_card (R : SimpleGraph V) (hR : R ≤ G)
    (D : Finset (G \ R).Subgraph) (hgood : ∀ H ∈ D, Good H.coe)
    (hD : IsDecomposition (G \ R) D) :
    (of_sdiff_decomposition R hR D hgood hD).pieces.card = D.card :=
  Finset.card_image_of_injective _ (liftLE_injective _)

end Packing

end CFSApproximation
