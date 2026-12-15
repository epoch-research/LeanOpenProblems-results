import Submission.Erdos406SparseFour
import Submission.Erdos406SparseSeven
import Submission.Erdos406Bounded

/-!
# Explicit unconditional consequences for the exact problem

These theorems combine an unbounded sparse-exponent classification, a bounded
kernel certificate, and the exact prefix count. None claims unrestricted
finiteness of the Erdős 406 solution set.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Erdos406Consequences

open Erdos406Partial Erdos406PrefixCount Erdos406SparseFour Erdos406Bounded

/-- In the original number variable, the sparse-exponent part of the exact
solution set consists of precisely the three known numbers. -/
theorem sparse_original_class (n : ℕ) :
    (n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0,1] ∧
      ∃ m : ℕ, n = 4^m ∧ (Nat.digits 3 m).sum ≤ 4) ↔
    n=1 ∨ n=4 ∨ n=256 := by
  constructor
  · rintro ⟨_, hc, m, rfl, hpop⟩
    rcases (sparse_four_exponent_class m).mp ⟨hpop,hc⟩ with rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by decide⟩, by decide, ⟨0, by decide, by decide⟩⟩
    · exact ⟨⟨2, by decide⟩, by decide, ⟨1, by decide, by decide⟩⟩
    · exact ⟨⟨8, by decide⟩, by decide, ⟨4, by decide, by decide⟩⟩

/-- Every new admissible power `4^m` has exponent at least 6561 and
at least five units of ternary digit sum. -/
theorem nontrivial_exponent_constraints (m : ℕ) (hc : Cantor (4^m))
    (h0 : m ≠ 0) (h1 : m ≠ 1) (h4 : m ≠ 4) :
    6561 ≤ m ∧ 5 ≤ (Nat.digits 3 m).sum := by
  constructor
  · by_contra h
    have hsmall : m ≤ 6560 := by omega
    have hclass := (exponents_le_6560 hsmall).mp hc
    rcases hclass with h | h | h <;> contradiction
  · by_contra h
    have hsparse : (Nat.digits 3 m).sum ≤ 4 := by omega
    have hclass := (sparse_four_exponent_class m).mp ⟨hsparse,hc⟩
    rcases hclass with h | h | h <;> contradiction

/-- The larger sparse-exponent certificate strengthens the digit-sum bound. -/
theorem nontrivial_exponent_constraints_seven (m : ℕ) (hc : Cantor (4^m))
    (h0 : m ≠ 0) (h1 : m ≠ 1) (h4 : m ≠ 4) :
    6561 ≤ m ∧ 8 ≤ (Nat.digits 3 m).sum :=
  ⟨(nontrivial_exponent_constraints m hc h0 h1 h4).1,
    Erdos406SparseSeven.nontrivial_exponent_sum_ge_eight m hc h0 h1 h4⟩

/-- At scale `3^k`, admissible exponents inject into the exactly `2^k`
passing residue classes. This is an explicit all-scale counting bound, not
an assertion of finiteness. -/
theorem solutions_below_three_pow_count (k : ℕ) :
    Fintype.card (SolutionsBelow (3^k)) ≤ 2^k := by
  let f : SolutionsBelow (3^k) → Passing k := fun e =>
    ⟨e.val, cantor_mod_pow (4^e.val.val) (k+1) e.property⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun x : Passing k => x.val) h
  calc
    Fintype.card (SolutionsBelow (3^k)) ≤ Fintype.card (Passing k) :=
      Fintype.card_le_of_injective f hinj
    _ = 2^k := count_passing k

#print axioms sparse_original_class
#print axioms nontrivial_exponent_constraints
#print axioms nontrivial_exponent_constraints_seven
#print axioms solutions_below_three_pow_count

end Erdos406Consequences
