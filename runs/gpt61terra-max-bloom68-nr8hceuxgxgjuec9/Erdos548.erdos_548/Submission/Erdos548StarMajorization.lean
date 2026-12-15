import Mathlib

/-! Majorization of sorted branch sizes by their prefixes. This purely
arithmetic lemma is independent of the unrestricted Erdős--Sós conjecture. -/
open Finset
open scoped Classical BigOperators
namespace Erdos548StarMajorization
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- Sum of the first j branch sizes. -/
def branchPrefix (r : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, r i
/-- Sum of branch sizes at indices j,...,p-1. -/
def branchTail (r : ℕ → ℕ) (p j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range p \ Finset.range j, r i

theorem prefix_add_tail (r : ℕ → ℕ) (p j : ℕ) (hj : j ≤ p) :
    branchPrefix r j + branchTail r p j = branchPrefix r p := by
  have hsub : Finset.range j ⊆ Finset.range p := Finset.range_mono hj
  have hh := Finset.sum_sdiff (f := r) hsub
  dsimp [branchPrefix,branchTail]
  omega

/-- For nonincreasing branch sizes, the average branchPrefix size is at least the
average branchTail size, without any division. -/
theorem sorted_prefix_tail_majorization (r : ℕ → ℕ) (p j : ℕ) (hj : j < p)
    (hsorted : ∀ i t, i ≤ t → t < p → r t ≤ r i) :
    j*branchTail r p j ≤ (p-j)*branchPrefix r j := by
  classical
  have hsub : Finset.range j ⊆ Finset.range p := Finset.range_mono (by omega)
  have hcard : (Finset.range p \ Finset.range j).card = p-j := by
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hsub]
    simp
  have hprefix : j*r j ≤ branchPrefix r j := by
    calc
      j*r j = ∑ _i ∈ Finset.range j, r j := by simp
      _ ≤ ∑ i ∈ Finset.range j, r i := by
        apply Finset.sum_le_sum
        intro i hi
        exact hsorted i j (by have := Finset.mem_range.mp hi; omega) hj
      _ = branchPrefix r j := rfl
  have htail : branchTail r p j ≤ (p-j)*r j := by
    calc
      branchTail r p j = ∑ i ∈ Finset.range p \ Finset.range j, r i := rfl
      _ ≤ ∑ _i ∈ Finset.range p \ Finset.range j, r j := by
        apply Finset.sum_le_sum
        intro i hi
        have hp := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
        have hnot := (Finset.mem_sdiff.mp hi).2
        have hji : j ≤ i := by
          have : ¬ i < j := by simpa using hnot
          omega
        exact hsorted j i hji hp
      _ = (p-j)*r j := by simp [hcard]
  have h1 := Nat.mul_le_mul_left j htail
  have h2 := Nat.mul_le_mul_left (p-j) hprefix
  have hr : j*((p-j)*r j) = (p-j)*(j*r j) := by ring
  omega

#print axioms prefix_add_tail
#print axioms sorted_prefix_tail_majorization
end Erdos548StarMajorization
