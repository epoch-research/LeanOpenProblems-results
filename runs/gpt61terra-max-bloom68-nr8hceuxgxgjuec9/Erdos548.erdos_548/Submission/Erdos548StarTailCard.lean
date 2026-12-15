import Submission.Erdos548StarMajorization

/-! Counting dependent leaf positions over a suffix of branch indices. -/
open Finset Erdos548StarMajorization
open scoped Classical BigOperators
namespace Erdos548StarTailCard
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- The set of leaf positions whose branch index is at least j has cardinality
exactly the j-th tail sum. -/
theorem tail_sigma_card (p : ℕ) (r : ℕ → ℕ) (j : ℕ) :
    ((Finset.univ.filter fun i : Fin p => j ≤ i.val).sigma
      (fun i => (Finset.univ : Finset (Fin (r i.val))))).card = branchTail r p j := by
  classical
  rw [Finset.card_sigma]
  simp only [Finset.card_univ,Fintype.card_fin]
  rw [Finset.sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun i => if j ≤ i then r i else 0) p]
  unfold branchTail
  have hset : Finset.range p \ Finset.range j =
      (Finset.range p).filter (fun i => j ≤ i) := by
    ext i
    simp [Finset.mem_sdiff,Finset.mem_range,not_lt]
  rw [hset,Finset.sum_filter]

#print axioms tail_sigma_card
end Erdos548StarTailCard
