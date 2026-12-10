import Submission.SparseBranch
import Submission.GraphRecursion

/-! # The sparse step of the graph-state recurrence -/

namespace Erdos184.SparseAssembly

universe u

open scoped Classical in
/-- A graph below the sparse threshold takes the children branch of the recurrence. -/
theorem sparse_step (S : SizeRecursion.GraphState.{u}) {c : ℝ}
    (hc : 144 ≤ c) (hn : 32 ≤ S.order)
    (hm : S.graph.edgeFinset.card * (Nat.log 2 S.order + 1)^16 ≤ S.order^2) :
    SizeRecursion.Step SizeRecursion.GraphState.order (fun R ↦ (Partition.best R.graph : ℝ)) c S := by
  classical
  apply Or.inr
  exact sparse_children SizeRecursion.GraphState.order (fun R ↦ (Partition.best R.graph : ℝ))
    (fun {_} _ H ↦ ⟨SizeRecursion.state H, rfl, rfl⟩) S.graph hc hn hm

open scoped Classical in
/-- The same step with the sparse threshold stated using `Nat.log2`. -/
theorem sparse_step_log2 (S : SizeRecursion.GraphState.{u}) {c : ℝ}
    (hc : 144 ≤ c) (hn : 32 ≤ S.order)
    (hm : S.graph.edgeFinset.card * (Nat.log2 S.order + 1)^16 ≤ S.order^2) :
    SizeRecursion.Step SizeRecursion.GraphState.order (fun R ↦ (Partition.best R.graph : ℝ)) c S := by
  classical
  rw [Nat.log2_eq_log_two] at hm
  exact sparse_step S hc hn hm

end Erdos184.SparseAssembly
