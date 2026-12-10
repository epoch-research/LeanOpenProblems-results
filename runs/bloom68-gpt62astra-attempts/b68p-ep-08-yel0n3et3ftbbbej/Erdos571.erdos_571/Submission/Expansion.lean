import Submission.ExpansionCopy
namespace Erdos571
/-- Root the two new poles, keep the old roots, and attach the poles only to
old nonroots. Each old edge becomes a private path with `k` new interiors. -/
theorem expansion (P : Template) (k : ℕ) (he : 0 < Fintype.card P.E) :
    ∃ Q : Template, Fintype.card Q.U = Fintype.card P.U + k * Fintype.card P.E ∧
      Fintype.card Q.E = (k+1) * Fintype.card P.E + Fintype.card P.U ∧
      ∀ (t : ℕ), 0 < t → ∀ {V : Type} (G : SimpleGraph V), Wiring P t k G → Nonempty (GoodCopy Q t G) := by
  refine ⟨Expansion.template P k, Expansion.card_nonroots P k, Expansion.card_labels P k, ?_⟩
  intro t ht V G W
  exact Expansion.goodCopy W ht (Fintype.card_pos_iff.mp he)
end Erdos571
