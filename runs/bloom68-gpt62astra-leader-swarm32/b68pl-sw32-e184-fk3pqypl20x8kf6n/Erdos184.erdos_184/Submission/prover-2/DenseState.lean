import Submission.DenseLocal
import Submission.Assembly
import Submission.GraphRecursion

/-! # Passing dense contraction estimates to the global graph-state recurrence -/
open scoped Classical

namespace Erdos184.DenseState
open Erdos184.SizeRecursion Erdos184.Partition
universe u

/-- The complementary case of the sparse recursion test. -/
abbrev Dense (S : GraphState.{u}) : Prop :=
  S.order^2 < S.graph.edgeFinset.card * (Nat.log 2 S.order + 1)^16

/-- A bound on the natural-valued optimal costs, linear in the number of
vertices removed, is exactly the dense side of the recurrence. -/
theorem step_of_contract
    (h : ∃ K N : ℕ, ∀ S : GraphState.{u}, N ≤ S.order → Dense S → ∃ R : GraphState.{u},
      R.order < S.order ∧ best S.graph ≤ best R.graph + K*(S.order - R.order)) :
    ∃ c : ℝ, ∃ N : ℕ, ∀ S : GraphState.{u}, N ≤ S.order → Dense S →
      Step GraphState.order (fun X ↦ (best X.graph : ℝ)) c S := by
  obtain ⟨K,N,h⟩ := h
  refine ⟨K,N,fun S hn hd ↦ ?_⟩
  obtain ⟨R,hord,hcost⟩ := h S hn hd
  have hc := (Nat.cast_le (α := ℝ)).mpr hcost
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hord.le] at hc
  exact Or.inl ⟨R,hord,hc⟩


/-- Final dense-step wrapper. The quantitative graph argument is pointwise in
`w`; in applications `R` is `SizeRecursion.state` of the one-portal graph. -/
theorem denseFromRemoval (K : ℕ → ℕ)
    (remove : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {M : ℕ} (w : DenseSeed.Witness G M 100 2002 64), ∃ R : GraphState.{u},
      2*R.order+w.core.card ≤ 2*Fintype.card V ∧ best G ≤ best R.graph + K M*w.core.card) :
    ∃ c : ℝ, ∃ N : ℕ, ∀ S : GraphState.{u}, N ≤ S.order → Dense S →
      Step GraphState.order (fun X ↦ (best X.graph : ℝ)) c S := by
  apply step_of_contract
  apply @DenseLocal.dense_contract GraphState.{u} GraphState.V
    (fun S ↦ S.instFintype) (fun S ↦ S.instDecidableEq) GraphState.graph (fun S ↦ best S.graph)
  intro M
  exact ⟨K M, fun S w ↦ remove S.graph w⟩

end Erdos184.DenseState
