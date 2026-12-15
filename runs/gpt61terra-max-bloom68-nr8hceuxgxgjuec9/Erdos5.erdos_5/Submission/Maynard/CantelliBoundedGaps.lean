import Submission.Maynard.CantelliWitness
import Submission.Maynard.GeneralBoundedGaps
import Submission.Maynard.ExplicitGap

/-!
# DHL(1476,2) and a smaller explicit bounded gap

The one-sided variance estimate sharpens the explicit test to 1,476
coordinates.  A tuple of primes just above 1,476, rather than a tuple of
primes with indices starting at 1,476, yields a smaller explicit diameter.
The prime-counting estimates below are proved from a small certified count,
a finite wheel bound, and Mathlib's explicit Chebyshev lower bound.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.CantelliBoundedGaps

open Maynard.GeneralBoundedGaps GPY.SelbergBridge

/-- **DHL(1476,2):** every fixed admissible set of 1,476 shifts has
arbitrarily large translates containing two distinct primes. -/
theorem dhl_1476_2 (S : Finset ℕ) (hcard : S.card = 1476) (hadm : Admissible S) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ (n + a).Prime ∧ (n + b).Prime := by
  obtain ⟨F, hF, hsupp, hscore⟩ := Maynard.CantelliWitness.exists_detector_witness
  exact dhl_of_score (m := 1475) (1 / 200 : ℝ) (by norm_num) (by norm_num)
    F hF hsupp hscore S hcard hadm

/-- The small prime count is checked by kernel reduction. -/
theorem prime_count_210 : Nat.primeCounting 210 = 46 := by decide

theorem totient_210 : Nat.totient 210 = 48 := by decide

/-- A finite `210`-wheel gives an upper bound on the number of primes up
to 1,476 without computing that much larger prime table. -/
theorem prime_count_1476_le : Nat.primeCounting 1476 ≤ 382 := by
  have h := Nat.primeCounting_add_le (a := 210) (k := 210)
    (by norm_num) (by norm_num) 1266
  have h' : Nat.primeCounting 1476 ≤ 46 + 48 * (1266 / 210 + 1) := by
    simpa only [show (210 : ℕ) + 1266 = 1476 by norm_num,
      prime_count_210, totient_210] using h
  norm_num at h'
  exact h'

/-- Chebyshev's explicit lower bound certifies at least 1,858 primes up to
27,871. -/
theorem prime_count_27871_ge : 1858 ≤ Nat.primeCounting 27871 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpos : 0 < Real.log (27871 : ℝ) := Real.log_pos (by norm_num)
  have hlogY : Real.log (27871 : ℝ) ≤ 15 * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < 27871 by norm_num)
      (show (27871 : ℝ) ≤ (2 : ℝ) ^ 15 by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogY1 : Real.log (27872 : ℝ) ≤ 15 * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < 27872 by norm_num)
      (show (27872 : ℝ) ≤ (2 : ℝ) ^ 15 by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hnum : (1857 : ℝ) * Real.log (27871 : ℝ) <
      (27871 : ℝ) * Real.log 2 - Real.log (27872 : ℝ) := by
    nlinarith
  have hcheb := Chebyshev.pi_ge 27871
  norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hcheb
  have hcountR : (1857 : ℝ) < (Nat.primeCounting 27871 : ℝ) :=
    ((lt_div_iff₀ hlogpos).2 hnum).trans_le hcheb
  have hcount : 1857 < Nat.primeCounting 27871 := by exact_mod_cast hcountR
  omega

/-- **Unconditional numerical bounded-gap theorem:** arbitrarily late gaps
between consecutive primes are at most 26,394. -/
theorem cofinal_bounded_prime_gaps_26394 :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ 26394 := by
  have hcount : Nat.primeCounting 1476 + 1476 ≤ Nat.primeCounting 27871 := by
    have hupper := prime_count_1476_le
    have hlower := prime_count_27871_ge
    omega
  obtain ⟨S, hcard, hadm, hbound⟩ :=
    exists_admissible_prime_interval 1476 27871 (by norm_num) hcount
  have hgap := cofinal_gap_le_of_tuple (lo := 1477) (hi := 27871) hbound
    (dhl_1476_2 S hcard hadm)
  simpa using hgap

/-- Some positive even gap of size at most 26,394 occurs infinitely often;
the proof does not identify its value. -/
theorem exists_repeated_even_gap :
    ∃ d : ℕ, 0 < d ∧ d ≤ 26394 ∧ Even d ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d :=
  Maynard.ExplicitGap.exists_repeated_even_gap_of_cofinal_bound 26394
    cofinal_bounded_prime_gaps_26394

#print axioms dhl_1476_2
#print axioms prime_count_210
#print axioms prime_count_1476_le
#print axioms prime_count_27871_ge
#print axioms cofinal_bounded_prime_gaps_26394
#print axioms exists_repeated_even_gap

end Maynard.CantelliBoundedGaps
