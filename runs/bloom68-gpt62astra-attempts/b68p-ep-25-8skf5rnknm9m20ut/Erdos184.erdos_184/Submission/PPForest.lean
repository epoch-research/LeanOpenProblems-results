import Submission.Interfaces

/-! The unused graph, when acyclic, has at most one edge per vertex. -/
namespace EG184.PP

open SimpleGraph

abbrev graphOf (R : Edges) : SimpleGraph ℕ := fromEdgeSet (R : Set (Sym2 ℕ))

theorem forestBound {V : Finset ℕ} {R : Edges} (hR : On V R) (h : (graphOf R).IsAcyclic) :
    R.card ≤ V.card := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  have hV : Nonempty (↥V) := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨⟨a, (hR he).1⟩⟩
  let H : SimpleGraph V := (graphOf R).induce (V : Set ℕ)
  have hH : H.IsAcyclic := h.induce _
  obtain ⟨T, hHT, _, hT⟩ :=
    (connected_top (V := ↥V)).exists_isTree_le_of_le_of_isAcyclic le_top hH
  have hsub : R ⊆ H.edgeFinset.image (Sym2.map (Subtype.val : V → ℕ)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb, hne⟩ := hR he
      refine Finset.mem_image.mpr ⟨s(⟨a,ha⟩,⟨b,hb⟩), ?_, rfl⟩
      exact mem_edgeFinset.mpr (show H.Adj _ _ from ⟨he, hne⟩)
  have hcard : T.edgeFinset.card + 1 = V.card := by simpa using hT.card_edgeFinset
  calc R.card ≤ _ := Finset.card_le_card hsub
       _ ≤ H.edgeFinset.card := Finset.card_image_le
       _ ≤ T.edgeFinset.card := Finset.card_le_card (edgeFinset_mono hHT)
       _ ≤ V.card := by omega

end EG184.PP
