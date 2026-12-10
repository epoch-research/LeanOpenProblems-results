import Submission.HeavyTagPeak713

namespace HeavyTag713

open scoped Classical in
/-- No oriented edge admits `M` genuine three-edge bypasses with globally disjoint
internal vertices, all away from the two ends. -/
def BookFree {V : Type*} (G : SimpleGraph V) (M : ℕ) :=
  ∀ {x y : V}, G.Adj x y → ¬ ∃ (u v : Fin M → V), Function.Injective (Sum.elim u v) ∧
    (∀ i, u i ≠ x ∧ u i ≠ y ∧ v i ≠ x ∧ v i ≠ y ∧ G.Adj x (u i) ∧
      G.Adj (u i) (v i) ∧ G.Adj (v i) y)

open scoped Classical in
/-- Full common-neighbor count, including its usual value on the diagonal. -/
noncomputable def cn {V : Type*} [Fintype V] (G : SimpleGraph V) (x z : V) : ℕ :=
  (G.neighborFinset x ∩ G.neighborFinset z).card

end HeavyTag713
