import Submission.SpectralEffective

/-!
# Growing 2-adic divisibility along adjacent totient collisions

This is an effective corollary of the separately bounded non-Fermat support
result, not a proof that the set of collisions is finite or infinite.
-/

namespace Research1003TwoAdic
open scoped Nat
open Finset
open Erdos1003.Spectral

/-- Each distinct odd non-Fermat support prime contributes a factor two to the
    totient.  The conclusion holds for every natural number, including zero. -/
theorem two_pow_nonFermat_count_dvd_totient (m : ℕ) :
    2^(nonFermatSupport m).card ∣ Nat.totient m := by
  have hsub : nonFermatSupport m ⊆ m.primeFactors := by
    intro p hp
    exact (mem_nonFermatSupport.mp hp).1
  have hprod : (∏ p ∈ nonFermatSupport m, (p-1)) ∣
      ∏ p ∈ m.primeFactors, (p-1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hpow : (∏ _p ∈ nonFermatSupport m, (2:ℕ)) ∣
      ∏ p ∈ nonFermatSupport m, (p-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := mem_nonFermatSupport.mp hp
    have hprime := (Nat.mem_primeFactors.mp hp'.1).1
    have hodd := hprime.odd_of_ne_two hp'.2.1
    obtain ⟨t, ht⟩ := hodd
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have := hprime.two_le
    omega
  have ht := prod_prime_pred_dvd_totient m
  simpa only [Finset.prod_const] using hpow.trans (hprod.trans ht)

/-- Beyond the effective bounded-support threshold, every collision has
    common totient divisible by the prescribed power of two. -/
theorem collision_two_power_eventually_dvd (K : ℕ) :
    ∀ n ≥ effectiveCollisionBound K,
      Nat.totient n = Nat.totient (n+1) → 2^K ∣ Nat.totient n := by
  intro n hn hphi
  by_contra hno
  have hleft : (nonFermatSupport n).card ≤ K := by
    by_contra! hh
    have hp := (Nat.pow_dvd_pow 2 (show K ≤ (nonFermatSupport n).card by omega)).trans
      (two_pow_nonFermat_count_dvd_totient n)
    exact hno hp
  have hright : (nonFermatSupport (n+1)).card ≤ K := by
    by_contra! hh
    have hp := (Nat.pow_dvd_pow 2 (show K ≤ (nonFermatSupport (n+1)).card by omega)).trans
      (two_pow_nonFermat_count_dvd_totient (n+1))
    rw [← hphi] at hp
    exact hno hp
  have hh := collision_lt_effectiveBound hphi hleft hright
  omega

/-- The elementary 2-adic divisor budget for any collision. -/
theorem odd_totient_divisor_budget {n k d : ℕ}
    (hn : 0 < n) (hphi : Nat.totient n = Nat.totient (n+1))
    (h2 : 2^k ∣ Nat.totient n) (hod : Odd d) (hd : d ∣ Nat.totient n) :
    2^(k+1)*d ≤ n+1 := by
  have hcop : (2^k).Coprime d := (Nat.coprime_two_left.mpr hod).pow_left k
  have hdiv : 2^k*d ∣ Nat.totient n := hcop.mul_dvd_of_dvd_of_dvd h2 hd
  have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr hn
  have hle := Nat.le_of_dvd hpos hdiv
  have hT : 2*Nat.totient n ≤ n+1 := by
    rcases Nat.even_or_odd n with he | ho
    · have h := Erdos1003.Partial.even_totient_le_half he
      omega
    · have h := Erdos1003.Partial.even_totient_le_half ho.add_one
      rw [← hphi] at h
      exact h
  rw [pow_succ]
  nlinarith

/-- At an effective threshold, every odd divisor of the common totient is
    constrained by the same power-of-two budget. -/
theorem eventual_odd_divisor_budget {K n d : ℕ}
    (hn : effectiveCollisionBound K ≤ n)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (hod : Odd d) (hd : d ∣ Nat.totient n) :
    2^(K+1)*d ≤ n+1 := by
  have hnpos : 0 < n := by
    by_contra! hh
    have hnzero : n=0 := by omega
    subst n
    norm_num at hphi
  have h2 := collision_two_power_eventually_dvd K n hn hphi
  exact odd_totient_divisor_budget hnpos hphi h2 hod hd

/-- A quantitative form of the `o(sqrt(n))` bound on the second-largest
    distinct odd prime factor of a common totient. -/
theorem eventual_two_prime_square_budget {K n r s : ℕ}
    (hn : effectiveCollisionBound K ≤ n)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hs : Nat.Prime s) (hs2 : s ≠ 2)
    (hne : r ≠ s) (hle : r ≤ s)
    (hrd : r ∣ Nat.totient n) (hsd : s ∣ Nat.totient n) :
    2^(K+1)*r^2 ≤ n+1 := by
  have hc : r.Coprime s := (Nat.coprime_primes hr hs).mpr hne
  have hdiv : r*s ∣ Nat.totient n := hc.mul_dvd_of_dvd_of_dvd hrd hsd
  have hod : Odd (r*s) := (hr.odd_of_ne_two hr2).mul (hs.odd_of_ne_two hs2)
  have hb := eventual_odd_divisor_budget hn hphi hod hdiv
  have hm := Nat.mul_le_mul_left (2^(K+1)) (Nat.mul_le_mul_left r hle)
  simpa [pow_two] using hm.trans hb

/-- The same budget applies to an odd prime that occurs twice in the common
    totient. -/
theorem eventual_repeated_prime_square_budget {K n r : ℕ}
    (hn : effectiveCollisionBound K ≤ n)
    (hphi : Nat.totient n = Nat.totient (n+1))
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hd : r^2 ∣ Nat.totient n) :
    2^(K+1)*r^2 ≤ n+1 := by
  apply eventual_odd_divisor_budget hn hphi
  · exact (hr.odd_of_ne_two hr2).pow
  · exact hd

#print axioms Research1003TwoAdic.two_pow_nonFermat_count_dvd_totient
#print axioms Research1003TwoAdic.collision_two_power_eventually_dvd
#print axioms Research1003TwoAdic.odd_totient_divisor_budget
#print axioms Research1003TwoAdic.eventual_odd_divisor_budget
#print axioms Research1003TwoAdic.eventual_two_prime_square_budget
#print axioms Research1003TwoAdic.eventual_repeated_prime_square_budget
end Research1003TwoAdic
