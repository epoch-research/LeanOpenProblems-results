import Submission.Reduction
import Submission.Upper

/-! # Definitions for the reverse smooth-prime implication -/

namespace Erdos821Converse

open Erdos821Finite Erdos821Upper

/-- A predecessor whose prime divisors are at most the r-th root of the prime. -/
def SmoothPred (r p : ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ^ r ≤ p

/-- A positive exponent chosen strictly between `1 - 1/r` and 1. -/
noncomputable def exponent (r : ℕ) : ℝ := 1 - 1 / (2 * (r : ℝ))

noncomputable def goodCandidates (n r : ℕ) : Finset ℕ := by
  classical
  exact (candidatePrimes n).filter (SmoothPred r)

noncomputable def roughCandidates (n r : ℕ) : Finset ℕ := by
  classical
  exact (candidatePrimes n).filter (fun p => ¬ SmoothPred r p)

noncomputable def weight (r p : ℕ) : ℝ := ((p - 1 : ℕ) : ℝ) ^ (-exponent r)

theorem exponent_pos {r : ℕ} (hr : 1 ≤ r) : 0 < exponent r := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  unfold exponent
  have hpos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hh : (1 : ℝ) / (2 * (r : ℝ)) < 1 := by
    rw [div_lt_one hpos]
    linarith
  linarith

theorem exponent_lt_one {r : ℕ} (hr : 1 ≤ r) : exponent r < 1 := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  unfold exponent
  have : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
  linarith

theorem sum_candidate_weights (n r : ℕ) :
    ∑ p ∈ candidatePrimes n, weight r p =
      (∑ p ∈ goodCandidates n r, weight r p) +
        ∑ p ∈ roughCandidates n r, weight r p := by
  classical
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

end Erdos821Converse
