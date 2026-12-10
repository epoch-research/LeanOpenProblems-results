import Submission.Parts

/-! Local operation requested from the cut-dense blocks and their routers. -/

namespace Erdos184.Retirement
open SimpleGraph Erdos184.Packing
open scoped Classical
universe u

/-- Large robust local cores can cover all edges induced on a substantial subset
    of the eligible vertices by an edge set of small (integral) packing number. -/
def MinorityAtScale : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : ℕ) (S : Finset V),
    10000 ≤ L → L^10000 ≤ Fintype.card V → Fintype.card V ≤ L^10001 →
    (∀ v, L^9999 ≤ G.degree v) → Fintype.card V ≤ 6 * S.card →
    ∃ (A : Finset V) (H : SimpleGraph V),
      A ⊆ S ∧ S.card ≤ 64 * A.card ∧ H ≤ G ∧
      (G.induce (A : Set V)).spanningCoe ≤ H ∧ P H ≤ 8 * Fintype.card V

end Erdos184.Retirement
