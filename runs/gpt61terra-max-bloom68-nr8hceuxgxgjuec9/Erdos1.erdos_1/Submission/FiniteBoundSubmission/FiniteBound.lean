import Submission.Spec
import Submission.FiniteBoundSubmission.ErdosMoser.SubsetSums

/-!
# A finite bound for the exact Erdős Problem 1 predicate

This is a corollary of Leo Moser's finite sum-of-squares inequality, not a proof
or disproof of `Erdos1.erdos_1`.  No nonemptiness or positivity hypothesis on
`A` or `N` is needed.  The support modules are independent of `Submission.Spec`.
-/

namespace Erdos1

open Finset

/-- The subtype-map injectivity used in `Spec` is exactly the LeanPool-style
finite-powerset formulation of distinct subset sums. -/
theorem subset_sum_injective_iff (A : Finset ℕ) :
    (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ↔
      FiniteBoundSubmission.ErdosMoser.HasDistinctSubsetSums A := by
  constructor
  · intro hinj S hS T hT hsum
    have heq : (⟨S, hS⟩ : A.powerset) = ⟨T, hT⟩ := hinj hsum
    exact congrArg Subtype.val heq
  · intro h S T hsum
    apply Subtype.ext
    exact h S.val S.property T.val T.property hsum

/-- The LeanPool formulation together with the interval constraint is
logically equivalent to the unmodified predicate in `Submission.Spec`. -/
theorem isSumDistinctSet_iff (A : Finset ℕ) (N : ℕ) :
    IsSumDistinctSet A N ↔
      A ⊆ Finset.Icc 1 N ∧ FiniteBoundSubmission.ErdosMoser.HasDistinctSubsetSums A := by
  constructor
  · rintro ⟨hsub, hinj⟩
    exact ⟨hsub, (subset_sum_injective_iff A).mp hinj⟩
  · rintro ⟨hsub, hdistinct⟩
    exact ⟨hsub, (subset_sum_injective_iff A).mpr hdistinct⟩

/-- Leo Moser's stronger sum-of-squares estimate for the exact `Spec` predicate. -/
theorem finite_sum_squares_bound {A : Finset ℕ} {N : ℕ}
    (hA : IsSumDistinctSet A N) :
    (4 : ℝ) ^ A.card - 1 ≤ 3 * ∑ a ∈ A, (a : ℝ) ^ 2 := by
  exact FiniteBoundSubmission.ErdosMoser.leoMoserVarianceBound
    ((isSumDistinctSet_iff A N).mp hA).2

/-- Unconditional finite Erdős–Moser bound, in the reals.  It applies in
particular to `A = ∅` and `N = 0`, without separate hypotheses. -/
theorem finite_bound_real {A : Finset ℕ} {N : ℕ}
    (hA : IsSumDistinctSet A N) :
    (4 : ℝ) ^ A.card - 1 ≤ 3 * (A.card : ℝ) * (N : ℝ) ^ 2 := by
  have hUpper : ∑ a ∈ A, (a : ℝ) ^ 2 ≤ (A.card : ℝ) * (N : ℝ) ^ 2 := by
    calc
      ∑ a ∈ A, (a : ℝ) ^ 2 ≤ ∑ _a ∈ A, (N : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro a ha
        have haN : a ≤ N := (Finset.mem_Icc.mp (hA.1 ha)).2
        have haNReal : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
        exact pow_le_pow_left₀ (Nat.cast_nonneg a) haNReal 2
      _ = (A.card : ℝ) * (N : ℝ) ^ 2 := by simp [nsmul_eq_mul]
  calc
    (4 : ℝ) ^ A.card - 1 ≤ 3 * ∑ a ∈ A, (a : ℝ) ^ 2 :=
      finite_sum_squares_bound hA
    _ ≤ 3 * ((A.card : ℝ) * (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hUpper (by norm_num)
    _ = 3 * (A.card : ℝ) * (N : ℝ) ^ 2 := by ring

/-- The same finite bound in `ℕ`; the subtraction is natural subtraction. -/
theorem finite_bound_nat {A : Finset ℕ} {N : ℕ}
    (hA : IsSumDistinctSet A N) :
    4 ^ A.card - 1 ≤ 3 * A.card * N ^ 2 := by
  have hone : 1 ≤ (4 : ℕ) ^ A.card := Nat.one_le_pow A.card 4 (by norm_num)
  have hreal := finite_bound_real hA
  have hcast : ((4 ^ A.card - 1 : ℕ) : ℝ) ≤
      ((3 * A.card * N ^ 2 : ℕ) : ℝ) := by
    simpa only [Nat.cast_sub hone, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_mul] using hreal
  exact_mod_cast hcast

end Erdos1
