import Submission.CloneComplete

/-! # Pruning the base of an eight-clone -/

open SimpleGraph Finset
open scoped Classical

namespace E713

/-- A square-free base with `J`-free eight-clone can be made `B`-free at a cost of at most
`10000` edges per vertex. -/
theorem prune_clone_base {V : Type*} [Fintype V] (F : SimpleGraph V) (hsq : SqFree F)
    (hfree : J.Free (eightClone F)) :
    ∃ F' : SimpleGraph V, F' ≤ F ∧ SqFree F' ∧ B.Free F' ∧
      F.edgeFinset.card ≤ F'.edgeFinset.card + 10000 * Fintype.card V := by
  let Φ (G : SimpleGraph V) : ℤ :=
    (G.edgeFinset.card : ℤ) - 10000 * (Fintype.card G.support : ℤ)
  let candidates := univ.filter (fun G : SimpleGraph V ↦ G ≤ F)
  have mem_candidates (G : SimpleGraph V) : G ∈ candidates ↔ G ≤ F := by simp [candidates]
  have hF := (mem_candidates F).2 le_rfl
  obtain ⟨G, hG, hmax⟩ := candidates.exists_max_image Φ ⟨F, hF⟩
  have hGF := (mem_candidates G).1 hG
  -- Isolating a supported vertex saves at least one support penalty and costs its degree.
  have hdeg (v : V) (hv : ∃ w, G.Adj v w) : 10000 ≤ G.degree v := by
    have hs : v ∈ G.support := G.mem_support.2 hv
    have hpos : 0 < Fintype.card G.support := Fintype.card_pos_iff.2 ⟨⟨v, hs⟩⟩
    have hsupport := G.card_support_deleteIncidenceSet hs
    have hedges := G.card_edgeFinset_deleteIncidenceSet v
    have h := hmax _ ((mem_candidates _).2 ((G.deleteIncidenceSet_le v).trans hGF))
    -- `Nat.card` compares cardinalities independently of the chosen `Fintype` instances.
    simp only [Φ, edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card]
      at h hpos hsupport hedges
    omega
  refine ⟨G, hGF, ?_, ?_, ?_⟩
  · intro a b c d hab hbc hcd hda
    exact hsq (hGF hab) (hGF hbc) (hGF hcd) (hGF hda)
  · intro hB
    have hclone : eightClone G ≤ eightClone F := fun _ _ hadj ↦ hGF hadj
    exact hfree ((clone_complete G hdeg hB).mono_right hclone)
  · have h := hmax F hF
    dsimp only [Φ] at h
    have hsize : Fintype.card F.support ≤ Fintype.card V := Fintype.card_subtype_le _
    omega

end E713
