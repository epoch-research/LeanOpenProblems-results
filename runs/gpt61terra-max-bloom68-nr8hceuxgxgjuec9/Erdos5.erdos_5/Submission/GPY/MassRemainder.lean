import Submission.GPY.Unweighted
import Submission.GPY.MomentComponents

/-!
# Unweighted GPY mass: a finite local-main-term reduction

Summing the independently proved unweighted remainder over all `k`-subsets
of the window yields a bound uniform in the particular shifts.  This file
makes the exact local lcm sum for the whole mass explicit.  Its asymptotic
is not proved here.
-/

open Finset
open scoped BigOperators

namespace GPY.MassRemainder

open GPY.Detector GPY.DivisorExpansion GPY.Unweighted GPY.MomentComponents

/-- The total of the exact unweighted lcm local main terms, over `k`-subsets. -/
noncomputable def localMass (X H R k ell : ℕ) : ℝ :=
  ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
    unweightedMain X R S (gpyCoefficient R ell S)

/-- Change the order of the sum over intervals and the sum over tuples. -/
theorem mass_eq_sum_squares (X H R k ell : ℕ) :
    mass X H R k ell =
      ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
        ∑ n ∈ Finset.Ioc X (2 * X), (truncated R ell S n) ^ 2 := by
  classical
  unfold mass aggregateWeight
  rw [Finset.sum_comm]

/-- There are at most `H^k` distinct `k`-subsets in the window. -/
theorem card_window_subsets_le (H k : ℕ) :
    ((Finset.Icc 1 H).powersetCard k).card ≤ H ^ k := by
  rw [Finset.card_powersetCard, Nat.card_Icc]
  simpa using Nat.choose_le_pow H k

/-- An explicit, unconditional bound for the difference between the actual
unweighted mass and its local lcm main term. -/
theorem mass_local_error_le (X H R k ell : ℕ) :
    |mass X H R k ell - localMass X H R k ell| ≤
      (H : ℝ) ^ k *
        (2 * (Real.log (R : ℝ) ^ (k + ell)) ^ 2 * (R ^ 2 : ℕ) *
          (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * k)) := by
  classical
  let P := (Finset.Icc 1 H).powersetCard k
  let E : ℝ := 2 * (Real.log (R : ℝ) ^ (k + ell)) ^ 2 * (R ^ 2 : ℕ) *
    (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * k)
  have hE : 0 ≤ E := by
    have hlog : 0 ≤ Real.log ((R ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    dsimp [E]
    positivity
  have hcard : (P.card : ℝ) ≤ (H : ℝ) ^ k := by
    exact_mod_cast card_window_subsets_le H k
  have heach : ∀ S ∈ P,
      |(∑ n ∈ Finset.Ioc X (2 * X), (truncated R ell S n) ^ 2) -
        unweightedMain X R S (gpyCoefficient R ell S)| ≤ E := by
    intro S hS
    have hk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simpa only [hk, E] using gpy_unweighted_error_le X R ell S
  rw [mass_eq_sum_squares, localMass, ← Finset.sum_sub_distrib]
  change |∑ S ∈ P, ((∑ n ∈ Finset.Ioc X (2 * X), (truncated R ell S n) ^ 2) -
      unweightedMain X R S (gpyCoefficient R ell S))| ≤ (H : ℝ) ^ k * E
  calc
    _ ≤ ∑ S ∈ P, |(∑ n ∈ Finset.Ioc X (2 * X), (truncated R ell S n) ^ 2) -
        unweightedMain X R S (gpyCoefficient R ell S)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ P, E := Finset.sum_le_sum heach
    _ = (P.card : ℝ) * E := by simp
    _ ≤ (H : ℝ) ^ k * E := mul_le_mul_of_nonneg_right hcard hE

#print axioms mass_eq_sum_squares
#print axioms card_window_subsets_le
#print axioms mass_local_error_le

end GPY.MassRemainder
