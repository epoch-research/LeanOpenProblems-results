import Submission.Erdos406SparseSeven.High
import Submission.Erdos406SparseSeven.LowA
import Submission.Erdos406SparseSeven.LowB
import Submission.Erdos406SparseSeven.LowC
import Submission.Erdos406SparseBudgetReduction

/-!
# A kernel-checked nonregular sparse-exponent classification

The digit-sum budget is seven.  The three finite tree families cover every
3-adic valuation by a symbolic stabilized-tail theorem.  This is an unbounded
restricted result and does not claim the unrestricted Erdős 406 conjecture.
-/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace Erdos406SparseSeven
open Erdos406Partial Erdos406PrefixCount Erdos406Progressions
open Erdos406SparseCertificates Erdos406SparseObstructions Erdos406Normalized
open Erdos406SparseThree Erdos406SparseFour Erdos406SparsePrefixTree
open Erdos406SparseSevenCert Erdos406SparseFiveCert Erdos406SparseBudgetReduction

theorem no_positive_seven (v u : ℕ) (hv : 1 ≤ v) (hu : u%3 ≠ 0)
    (hcost : (Nat.digits 3 u).sum ≤ 7) : ¬ Cantor (4^(3^v*u)) := by
  by_cases hs : v ≤ 40
  · have hh := lowA_checked v hv hs
    simpa only [Nat.zero_add] using low_tree_forbids 0 v 7 48 u hh hu hcost
  · have hsmall : 4^0 < 3^(v+1) := by simpa using three_pow_gt_one v
    have hcert : (tree 7 (highTest (4^0*80343278229508668043)) 42).isEmpty = true := highA
    have hq : Q (42-1) % 3^42 = 80343278229508668043 := by
      have h : 42-1 = 41 := by omega
      rw [h]
      exact q42
    have hh := high_tree_forbids 0 7 42 80343278229508668043 v u
      (by decide) (by omega) hsmall hq hcert hu hcost
    simpa only [Nat.zero_add] using hh

theorem no_one_shift_six (v u : ℕ) (hv : 2 ≤ v) (hu : u%3 ≠ 0)
    (hcost : (Nat.digits 3 u).sum ≤ 6) : ¬ Cantor (4^(1+3^v*u)) := by
  by_cases hs : v ≤ 27
  · have hh := lowB_checked v hv hs
    exact low_tree_forbids 1 v 6 42 u hh hu hcost
  · have hsmall : 4^1 < 3^(v+1) := four_lt_three_pow v (by omega)
    have hq : Q (29-1) % 3^29 = 28881270545965 := by
      have h : 29-1 = 28 := by omega
      rw [h]
      exact q29
    exact high_tree_forbids 1 6 29 28881270545965 v u
      (by decide) (by omega) hsmall hq highB hu hcost

theorem no_four_shift_five (v u : ℕ) (hv : 2 ≤ v) (hu : u%3 ≠ 0)
    (hcost : (Nat.digits 3 u).sum ≤ 5) : ¬ Cantor (4^(4+3^v*u)) := by
  by_cases hs : v ≤ 17
  · have hh := lowC_checked v hv hs
    exact low_tree_forbids 4 v 5 30 u hh hu hcost
  · have hsmall : 4^4 < 3^(v+1) := by
      have hp := Nat.pow_le_pow_right (n := 3) (by decide) (show 6 ≤ v+1 by omega)
      norm_num at hp ⊢
      omega
    have hq : Q (19-1) % 3^19 = 235352482 := by
      have h : 19-1 = 18 := by omega
      rw [h]
      exact q19
    exact high_tree_forbids 4 5 19 235352482 v u
      (by decide) (by omega) hsmall hq highC hu hcost

/-- Exact classification for all exponents with ternary digit sum at most 7. -/
theorem sparse_seven_exponent_class (m : ℕ) :
    ((Nat.digits 3 m).sum ≤ 7 ∧ Cantor (4^m)) ↔ m=0 ∨ m=1 ∨ m=4 := by
  constructor
  · rintro ⟨hpop,hc⟩
    apply classify_of_branch_bounds 7 (by decide) ?_ ?_ ?_ m hpop hc
    · exact no_positive_seven
    · intro v u hv hu h
      exact no_one_shift_six v u hv hu (by omega)
    · intro v u hv hu h
      exact no_four_shift_five v u hv hu (by omega)
  · rintro (rfl | rfl | rfl) <;> decide +kernel

/-- Any hypothetical further solution has exponent digit sum at least eight. -/
theorem nontrivial_exponent_sum_ge_eight (m : ℕ)
    (hc : Cantor (4^m)) (h0 : m ≠ 0) (h1 : m ≠ 1) (h4 : m ≠ 4) :
    8 ≤ (Nat.digits 3 m).sum := by
  by_contra hn
  have hs : (Nat.digits 3 m).sum ≤ 7 := by omega
  rcases (sparse_seven_exponent_class m).mp ⟨hs,hc⟩ with h | h | h
  · exact h0 h
  · exact h1 h
  · exact h4 h

/-- In the original variable, the restricted solution set is exactly
`{1,4,256}`. -/
theorem sparse_seven_original_class (n : ℕ) :
    (n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0,1] ∧
      ∃ m : ℕ, n = 4^m ∧ (Nat.digits 3 m).sum ≤ 7) ↔
    n=1 ∨ n=4 ∨ n=256 := by
  constructor
  · rintro ⟨_, hc, m, rfl, hpop⟩
    rcases (sparse_seven_exponent_class m).mp ⟨hpop,hc⟩ with rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by decide⟩, by decide, ⟨0, by decide, by decide⟩⟩
    · exact ⟨⟨2, by decide⟩, by decide, ⟨1, by decide, by decide⟩⟩
    · exact ⟨⟨8, by decide⟩, by decide, ⟨4, by decide, by decide⟩⟩

theorem finite_sparse_seven :
    {n : ℕ | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0,1] ∧
      ∃ m : ℕ, n = 4^m ∧ (Nat.digits 3 m).sum ≤ 7}.Finite := by
  have heq : {n : ℕ | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0,1] ∧
      ∃ m : ℕ, n = 4^m ∧ (Nat.digits 3 m).sum ≤ 7} = {1,4,256} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact sparse_seven_original_class n
  rw [heq]
  exact Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))

#print axioms no_positive_seven
#print axioms no_one_shift_six
#print axioms no_four_shift_five
#print axioms sparse_seven_exponent_class
#print axioms sparse_seven_original_class
#print axioms finite_sparse_seven
end Erdos406SparseSeven
