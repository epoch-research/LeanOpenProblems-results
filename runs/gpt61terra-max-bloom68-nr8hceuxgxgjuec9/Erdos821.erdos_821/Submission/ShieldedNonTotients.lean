import Submission.NonTotientsBridge

/-!
# A multiplicative family of even non-totients

If `u > 1` is odd and all of its divisors are congruent to one modulo three,
then no natural number has totient `2 * u`.  This condition holds, for example,
for products of primes congruent to one modulo three.  This restricted family
is not a proof or disproof of the large-fiber conjecture.
-/

namespace Erdos821.NonTotients

/-- Only 2 and 3 can divide a preimage of a shielded target. -/
theorem prime_with_predecessor_dvd_shielded {u p : ℕ}
    (huodd : Odd u) (hu : ∀ d : ℕ, d ∣ u → d ≡ 1 [MOD 3])
    (hp : p.Prime) (hpred : p - 1 ∣ 2 * u) : p = 2 ∨ p = 3 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hpred
  have ha' : a = 1 ∨ a = 2 := (Nat.dvd_prime Nat.prime_two).mp ha
  have hbodd : Odd b := huodd.of_dvd_nat hb
  have hb3 : b % 3 = 1 := by simpa [Nat.ModEq] using hu b hb
  have hp2 := hp.two_le
  have hbpos : 0 < b := by obtain ⟨t, ht⟩ := hbodd; omega
  by_cases hb1 : b = 1
  · rw [hb1] at hab
    rcases ha' with h | h <;> omega
  · have hble : 2 ≤ b := by omega
    have htwo : 2 ∣ b + 1 := by
      obtain ⟨t, ht⟩ := hbodd
      exact ⟨t + 1, by omega⟩
    have hthree : 3 ∣ 2 * b + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    rcases ha' with rfl | rfl
    · simp only [one_mul] at hab
      have hform : p = b + 1 := by omega
      have h2p : 2 ∣ p := by rw [hform]; exact htwo
      have h := (Nat.dvd_prime hp).mp h2p
      omega
    · have hform : p = 2 * b + 1 := by omega
      have h3p : 3 ∣ p := by rw [hform]; exact hthree
      have h := (Nat.dvd_prime hp).mp h3p
      omega

/-- No value in the shielded family is a totient. -/
theorem not_totient_two_mul_shielded {u : ℕ} (hu1 : 1 < u) (huodd : Odd u)
    (hu : ∀ d : ℕ, d ∣ u → d ≡ 1 [MOD 3]) (m : ℕ) :
    Nat.totient m ≠ 2 * u := by
  obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have hqodd : Odd q := huodd.of_dvd_nat hqu
  have hqmod : q % 3 = 1 := by simpa [Nat.ModEq] using hu q hqu
  have hq3 : 3 < q := by
    have hq2 := hq.two_le
    obtain ⟨t, ht⟩ := hqodd
    omega
  intro hm
  have hsupp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 := by
    intro p hp hpm
    exact prime_with_predecessor_dvd_shielded huodd hu hp
      (Erdos821Necessary.prime_predecessor_dvd_fibre hm hp hpm)
  have hqphi : q ∣ Nat.totient m := by rw [hm]; exact hqu.trans (dvd_mul_left u 2)
  rcases prime_dvd_totient_or_predecessor hq hqphi with hqm | ⟨p, hpm, hqp⟩
  · have := hsupp q hq hqm
    omega
  · have hp := Nat.prime_of_mem_primeFactors hpm
    have hpm' := Nat.dvd_of_mem_primeFactors hpm
    rcases hsupp p hp hpm' with rfl | rfl
    · simp at hqp
      omega
    · have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) (by simpa using hqp)
      omega

/-- Congruence restrictions on all prime factors propagate to each divisor. -/
theorem divisor_mod_three_of_prime_factors {u : ℕ} (huodd : Odd u)
    (hu : ∀ p ∈ u.primeFactors, p ≡ 1 [MOD 3])
    {d : ℕ} (hd : d ∣ u) : d ≡ 1 [MOD 3] := by
  have hdodd : Odd d := huodd.of_dvd_nat hd
  have hd0 : d ≠ 0 := by obtain ⟨t, ht⟩ := hdodd; omega
  rw [Nat.prod_primeFactors_pow_factorization hd0]
  have h : (∏ p ∈ d.primeFactors, p ^ d.factorization p) ≡
      (∏ _p ∈ d.primeFactors, (1 : ℕ)) [MOD 3] := by
    apply Nat.ModEq.prod
    intro p hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpu : p ∣ u := hpd.trans hd
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hu0 : u ≠ 0 := by obtain ⟨t, ht⟩ := huodd; omega
    have hmem : p ∈ u.primeFactors := (Nat.mem_primeFactors).2 ⟨hprime, hpu, hu0⟩
    have hm := (hu p hmem).pow (d.factorization p)
    simpa using hm
  simpa using h

end Erdos821.NonTotients

namespace Erdos821

/-- The specified inverse-totient count vanishes on the shielded family. -/
theorem g_two_mul_shielded_eq_zero {u : ℕ} (hu1 : 1 < u) (huodd : Odd u)
    (hu : ∀ d : ℕ, d ∣ u → d ≡ 1 [MOD 3]) : g (2 * u) = 0 := by
  apply (g_eq_zero_iff_empty _).2
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact NonTotients.not_totient_two_mul_shielded hu1 huodd hu m

/-- Every nontrivial product of prime powers with primes congruent to one mod
three, when doubled, is an even non-totient. -/
theorem g_two_mul_prime_factors_one_mod_three_eq_zero {u : ℕ} (hu1 : 1 < u)
    (hu : ∀ p ∈ u.primeFactors, p ≡ 1 [MOD 3]) : g (2 * u) = 0 := by
  have hu0 : u ≠ 0 := by omega
  have huodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have h2u : 2 ∣ u := by obtain ⟨t, ht⟩ := he; exact ⟨t, by omega⟩
    have hmem : 2 ∈ u.primeFactors := (Nat.mem_primeFactors).2 ⟨Nat.prime_two, h2u, hu0⟩
    have h := hu 2 hmem
    norm_num [Nat.ModEq] at h
  exact g_two_mul_shielded_eq_zero hu1 huodd
    (fun d hd => NonTotients.divisor_mod_three_of_prime_factors huodd hu hd)

/-- A non-prime-power instance: `182 = 2 * 7 * 13` is not a totient. -/
theorem g_one_hundred_eighty_two_eq_zero : g 182 = 0 := by
  have h : g (2 * 91) = 0 := by
    apply g_two_mul_prime_factors_one_mod_three_eq_zero (by norm_num)
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hdiv : p ∣ 7 * 13 := by norm_num at hpd ⊢; exact hpd
    rcases hpprime.dvd_mul.mp hdiv with h7 | h13
    · have h := (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h7
      have hp2 := hpprime.two_le
      rcases h with h | rfl
      · omega
      · norm_num [Nat.ModEq]
    · have h := (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h13
      have hp2 := hpprime.two_le
      rcases h with h | rfl
      · omega
      · norm_num [Nat.ModEq]
  norm_num at h
  exact h

end Erdos821

#print axioms Erdos821.NonTotients.not_totient_two_mul_shielded
#print axioms Erdos821.g_two_mul_shielded_eq_zero
#print axioms Erdos821.NonTotients.divisor_mod_three_of_prime_factors
#print axioms Erdos821.g_two_mul_prime_factors_one_mod_three_eq_zero
#print axioms Erdos821.g_one_hundred_eighty_two_eq_zero

