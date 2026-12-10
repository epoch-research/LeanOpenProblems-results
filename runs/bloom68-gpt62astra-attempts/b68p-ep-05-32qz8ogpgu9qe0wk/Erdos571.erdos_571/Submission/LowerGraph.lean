import Submission.Common

/-! A heaviest level of a vector-valued function as an undirected graph on two tagged parts. -/

namespace Ex571.Lower
open SimpleGraph Finset
open scoped Classical
noncomputable section

abbrev Host (b : ℕ) (K : Type) := Bool × (Fin b → K)

def levelGraph {a b : ℕ} {K : Type} (F : (Fin b → K) × (Fin b → K) → Fin a → K)
    (l : Fin a → K) : SimpleGraph (Host b K) :=
  .fromRel fun v w ↦ v.1 = false ∧ w.1 = true ∧ F (v.2, w.2) = l

lemma levelGraph_edges {a b : ℕ} {K : Type} [Fintype K]
    (F : (Fin b → K) × (Fin b → K) → Fin a → K) (l : Fin a → K) :
    (univ.filter fun p ↦ F p = l).card ≤ (levelGraph F l).edgeFinset.card := by
  let edge (p : (Fin b → K) × (Fin b → K)) : Sym2 (Host b K) := s((false, p.1), (true, p.2))
  apply card_le_card_of_injOn edge
  · intro p hp
    apply mem_edgeFinset.mpr
    apply (mem_edgeSet _).mpr
    refine ⟨by simp, Or.inl ⟨rfl, rfl, ?_⟩⟩
    exact (mem_filter.mp hp).2
  · intro p _ q _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h₁, h₂⟩ | ⟨h, _⟩
    · exact Prod.ext (Prod.mk.inj h₁).2 (Prod.mk.inj h₂).2
    · cases h

/-- Transport the tagged graph to the required `Fin` vertex type. -/
lemma transport_graph {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    {n d : ℕ} (hcard : Fintype.card V = n) (hfree : H.Free G) (hedges : d ≤ G.edgeFinset.card) :
    ∃ G' : SimpleGraph (Fin n), H.Free G' ∧ d ≤ G'.edgeFinset.card := by
  let e := Fintype.equivFinOfCardEq hcard
  let iso := Iso.map e G
  refine ⟨_, (free_congr_right iso).mp hfree, hedges.trans_eq ?_⟩
  let _ : DecidableRel (G.map e).Adj := fun _ _ ↦ Classical.propDecidable _
  exact iso.card_edgeFinset_eq

end
end Ex571.Lower
