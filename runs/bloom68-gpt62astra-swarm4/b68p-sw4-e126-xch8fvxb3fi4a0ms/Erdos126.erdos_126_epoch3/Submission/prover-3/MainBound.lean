import Submission.Combinatorial
import Submission.Kernel

/-! # Cardinal estimate for a finite set with prime-supported pair sums -/

namespace E126

theorem main_bound (A S : Finset ℕ) (hA : ∀ x ∈ A, x ≠ 0) (hS : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 1024 + 10*(S.card+1)^3 := by
  refine main_bound_of_local kernel_est ?_ A S hA hS hs
  intro p x y z hp hx hy hz hyz t ht hxy hxz
  exact close_sep hp hx hy hz hyz ht (le_sub_iff_add_le.mp hxy) (le_sub_iff_add_le.mp hxz)

end E126
