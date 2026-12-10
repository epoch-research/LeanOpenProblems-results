import Submission.LocalDefs

/-! The linear path/cycle decomposition input to rough stripping. -/

open SimpleGraph
universe u
namespace Weighted184.Rough

/-- A linear-size edge decomposition; the already closed pieces (and any
single edges) are collected in `P`. No restriction on the path endpoints. -/
def PathPartition : Prop := ∃ A : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V),
  ∃ (P : Blocks V) (k : ℕ) (a b : Fin k → V) (p : ∀ i, H.Walk (a i) (b i)),
    Packing H P ∧ P.card + k ≤ A * Fintype.card V ∧ (∀ i, (p i).IsPath) ∧
    (∀ i, Disjoint (p i).toSubgraph.edgeSet (used P)) ∧
    (∀ i j, i ≠ j → Disjoint (p i).toSubgraph.edgeSet (p j).toSubgraph.edgeSet) ∧
    (∀ e ∈ H.edgeSet, e ∈ used P ∨ ∃ i, e ∈ (p i).toSubgraph.edgeSet)

end Weighted184.Rough
