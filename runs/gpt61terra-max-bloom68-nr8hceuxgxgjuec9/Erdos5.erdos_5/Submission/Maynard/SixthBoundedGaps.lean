import Submission.Maynard.SixthSmoothWitness
import Submission.Maynard.GeneralBoundedGaps
import Submission.Maynard.ExplicitGap

/-!
# DHL(395,2) and an explicit numerical bounded gap

The shifted sixth-moment seven-layer profile yields a strict Maynard
witness in 395 dimensions.  An explicit 60-primorial wheel certifies an
admissible set of 395 prime shifts in `[397,3347]`.  The wheel count is
checked by kernel reduction; primality of every retained shift follows
from the least-prime-factor square bound.  No large primality table or
`native_decide` is used.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Maynard.SixthBoundedGaps

open Maynard.GeneralBoundedGaps GPY.SelbergBridge

/-- **DHL(395,2):** every fixed admissible 395-element shift set has
arbitrarily large translates containing two different primes. -/
theorem dhl_395_2 (S : Finset ℕ) (hcard : S.card = 395) (hadm : Admissible S) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ (n + a).Prime ∧ (n + b).Prime := by
  obtain ⟨F, hF, hsupp, hscore⟩ := Maynard.SixthSmoothWitness.exists_detector_witness
  exact dhl_of_score (m := 394) (1 / 1000000 : ℝ) (by norm_num) (by norm_num)
    F hF hsupp hscore S hcard hadm

/-- The explicit wheel is the primorial through 60. -/
theorem primorial_60_eq :
    primorial 60 = 1922760350154212639070 := by decide

/-- The number of 60-wheel-coprime shifts in `[397,3347]` is 395. -/
theorem wheel_count :
    ((Finset.Icc 397 3347).filter (fun n => (primorial 60).Coprime n)).card = 395 := by
  rw [primorial_60_eq]
  decide

/-- A wheel-coprime integer in this range is prime: any composite would
have a prime factor at most 60. -/
theorem prime_of_wheel_coprime {n : ℕ} (hlo : 397 ≤ n) (hhi : n ≤ 3347)
    (hcop : (primorial 60).Coprime n) : n.Prime := by
  by_contra hnot
  have hnpos : 0 < n := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hnpos hnot
  have hsmall : n.minFac ≤ 60 := by
    by_contra h
    have h61 : 61 ≤ n.minFac := by omega
    have hpow : (61 : ℕ) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h61 2
    norm_num at hpow
    omega
  have hd : n.minFac ∣ primorial 60 := hp.dvd_primorial_iff.mpr hsmall
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd (Nat.minFac_dvd n)) hcop

/-- A completely explicit admissible 395-tuple with diameter at most 2,950. -/
theorem exists_admissible_tuple :
    ∃ S : Finset ℕ, S.card = 395 ∧ Admissible S ∧
      ∀ a ∈ S, 397 ≤ a ∧ a ≤ 3347 := by
  classical
  let S := (Finset.Icc 397 3347).filter (fun n => (primorial 60).Coprime n)
  have hcard : S.card = 395 := wheel_count
  have hprime (a : ℕ) (ha : a ∈ S) : a.Prime ∧ 397 ≤ a ∧ a ≤ 3347 := by
    have h := Finset.mem_filter.mp ha
    have hI := Finset.mem_Icc.mp h.1
    exact ⟨prime_of_wheel_coprime hI.1 hI.2 h.2, hI.1, hI.2⟩
  have hadm : Admissible S := by
    apply Maynard.PrimeTupleBound.large_primes_admissible S
    intro a ha
    have h := hprime a ha
    exact ⟨h.1, by rw [hcard]; omega⟩
  exact ⟨S, hcard, hadm, fun a ha => ⟨(hprime a ha).2.1, (hprime a ha).2.2⟩⟩

/-- Arbitrarily late gaps between consecutive primes are at most 2,950. -/
theorem cofinal_bounded_prime_gaps_2950 :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ 2950 := by
  obtain ⟨S, hcard, hadm, hbound⟩ := exists_admissible_tuple
  have hgap := cofinal_gap_le_of_tuple (lo := 397) (hi := 3347) hbound
    (dhl_395_2 S hcard hadm)
  simpa using hgap

/-- Some positive even gap at most 2,950 occurs infinitely often.  Its value
is not identified by this theorem. -/
theorem exists_repeated_even_gap :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2950 ∧ Even d ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d :=
  Maynard.ExplicitGap.exists_repeated_even_gap_of_cofinal_bound 2950
    cofinal_bounded_prime_gaps_2950

#print axioms dhl_395_2
#print axioms primorial_60_eq
#print axioms wheel_count
#print axioms prime_of_wheel_coprime
#print axioms exists_admissible_tuple
#print axioms cofinal_bounded_prime_gaps_2950
#print axioms exists_repeated_even_gap

end Maynard.SixthBoundedGaps
