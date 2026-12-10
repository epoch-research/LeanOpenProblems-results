import Submission.EvenCore
import Submission.Linear

/-! Extend partitions of two edge-disjoint pieces.  In particular, it suffices
for Erdős 184 to prove a linear estimate on graphs of exclusively even degrees. -/

namespace E184Research
open SimpleGraph E184Base Audit184
open scoped Classical
universe u
variable {V : Type u}

/-- A change of ambient graph without changing the vertices or edges of a part. -/
def liftPiece {A G : SimpleGraph V} (h : A ≤ G) (H : A.Subgraph) : G.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub := fun a ↦ h (H.adj_sub a)
  edge_vert := H.edge_vert
  symm := H.symm

@[simp] theorem liftPiece_edgeSet {A G : SimpleGraph V} (h : A ≤ G) (H : A.Subgraph) :
    (liftPiece h H).edgeSet = H.edgeSet := rfl

@[simp] theorem liftPiece_coe {A G : SimpleGraph V} (h : A ≤ G) (H : A.Subgraph) :
    (liftPiece h H).coe = H.coe := rfl

/-- Glue arbitrary decompositions of a graph `K` and its relative edge complement in `G`. -/
theorem join_decomp {K G : SimpleGraph V} (h : K ≤ G)
    (A : Finset K.Subgraph) (B : Finset (G \ K).Subgraph)
    (hA : IsDecomposition K A) (hB : IsDecomposition (G \ K) B) :
    IsDecomposition G (A.image (liftPiece h) ∪ B.image (liftPiece sdiff_le)) := by
  classical
  apply (decomposition_iff_unique _).mpr
  intro e he
  have leftCover := (decomposition_iff_unique _).mp hA
  have rightCover := (decomposition_iff_unique _).mp hB
  have hnot (T : (G \ K).Subgraph) (het : e ∈ T.edgeSet) : e ∉ K.edgeSet := by
    have heGK := T.edgeSet_subset het
    rw [edgeSet_sdiff] at heGK
    exact heGK.2
  by_cases hK : e ∈ K.edgeSet
  · obtain ⟨P, ⟨hP, heP⟩, hu⟩ := leftCover e hK
    refine ⟨liftPiece h P, ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP), heP⟩, ?_⟩
    rintro L ⟨hL, heL⟩
    rcases Finset.mem_union.mp hL with ha | hb
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ha
      exact congrArg (liftPiece h) (hu T ⟨hT, heL⟩)
    · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hb
      exact (hnot T heL hK).elim
  · have heGK : e ∈ (G \ K).edgeSet := by rw [edgeSet_sdiff]; exact ⟨he, hK⟩
    obtain ⟨P, ⟨hP, heP⟩, hu⟩ := rightCover e heGK
    refine ⟨liftPiece sdiff_le P, ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP), heP⟩, ?_⟩
    rintro L ⟨hL, heL⟩
    rcases Finset.mem_union.mp hL with ha | hb
    · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ha
      exact (hK (T.edgeSet_subset heL)).elim
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hb
      exact congrArg (liftPiece sdiff_le) (hu T ⟨hT, heL⟩)

theorem join_fits [Fintype V] [DecidableEq V] {K G : SimpleGraph V} (h : K ≤ G) {a b : ℝ}
    (hK : Fits K a) (hR : Fits (G \ K) b) : Fits G (a+b) := by
  classical
  obtain ⟨A, ha, hA, hca⟩ := hK
  obtain ⟨B, hb, hB, hcb⟩ := hR
  let P := A.image (liftPiece h)
  let Q := B.image (liftPiece (sdiff_le : G \ K ≤ G))
  refine ⟨P ∪ Q, ?_, join_decomp h A B hA hB, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hP | hQ
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hP
      exact ha T hT
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hQ
      exact hb T hT
  · have hnat : (P ∪ Q).card ≤ A.card + B.card :=
      (Finset.card_union_le P Q).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    exact (show ((P ∪ Q).card : ℝ) ≤ A.card + B.card by exact_mod_cast hnat).trans (add_le_add hca hcb)

end E184Research
