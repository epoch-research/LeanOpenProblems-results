import Submission.HeavyAPI

/-! The one-length counting statement used to construct light families. -/

namespace Erdos571.Heavy

open scoped Classical in
/-- Counting input for one length. The recursion invokes this only for `2 ≤ l ≤ k`,
so that `1 : Fin (l+1)` is the genuine second vertex. -/
def SingleLevel (k s l B₀ K : ℕ) : Prop :=
  ∃ C D₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), D₀ ≤ D → (∀ w, G.degree w ≤ D) → ∀ P : Finset (Seq V l),
    (∀ p ∈ P, Follows G p ∧ Function.Injective p) →
    (∀ u v y : V, (P.filter fun p ↦ p 0 = u ∧ p 1 = v ∧ p (Fin.last l) = y).card ≤ B₀) →
    (∀ p ∈ P, Rich G l C (p 0) (p (Fin.last l))) →
    ¬ Nonempty (DoubleHub G k s) → K * P.card ≤ Fintype.card V * D^l

end Erdos571.Heavy
