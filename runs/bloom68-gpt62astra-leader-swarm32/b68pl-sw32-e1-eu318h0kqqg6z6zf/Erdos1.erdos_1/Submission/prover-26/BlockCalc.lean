import Submission.Core

/-! # Column sums of a cycle of coupled blocks -/

namespace Erdos1Construction

open scoped BigOperators
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each old column is supported on one block; the coupling adds one entry of `1/2`. -/
theorem colSum_block {B : Matrix ι ι ℚ} {h : ι} {s : ℚ} {p : ℕ}
    (hc : ColSum B s) : ColSum (block p B h) (s + 1/2) := by
  rintro ⟨a,b⟩
  simp only [block, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_irrel, hc b]
  · have hh (i : Cycle p × ι) : (i.2 = h ∧ a = nxt i.1) ↔ i = (a-1,h) := by
      rcases i with ⟨j,k⟩
      simp [Prod.ext_iff, nxt, eq_sub_iff_add_eq, and_comm, eq_comm]
    simp [hh]

end Erdos1Construction
