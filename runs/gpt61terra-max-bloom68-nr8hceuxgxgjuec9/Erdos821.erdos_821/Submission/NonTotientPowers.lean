import Submission.NonTotientsBridge

/-! A prime congruent to 1 mod 3 and its positive powers give even non-totients. -/

namespace Erdos821.NonTotients

/-- The predecessor of every prime factor of a putative preimage restricts it to 2 or 3. -/
theorem prime_with_predecessor_dvd_prime_power {q p k : ℕ}
    (hq : q.Prime) (hq3 : 3 < q) (hqmod : q ≡ 1 [MOD 3])
    (hp : p.Prime) (hpred : p - 1 ∣ 2 * q ^ k) : p = 2 ∨ p = 3 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hpred
  have ha' : a = 1 ∨ a = 2 := (Nat.dvd_prime Nat.prime_two).mp ha
  obtain ⟨j, _, hb⟩ := (Nat.dvd_prime_pow hq).mp hb
  rw [hb] at hab
  have hp2 := hp.two_le
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero] at hab
    rcases ha' with h | h <;> omega
  · have hqpow : q ≤ q ^ j := by
      have h := Nat.pow_le_pow_right hq.pos (show 1 ≤ j by omega)
      simpa using h
    have hqodd : Odd q := hq.odd_iff.mpr (by omega)
    have hq2 : q % 2 = 1 := by
      obtain ⟨t, ht⟩ := hqodd
      omega
    have hpow2 : q ^ j % 2 = 1 := by
      have hqm : q ≡ 1 [MOD 2] := by simpa [Nat.ModEq] using hq2
      have h := hqm.pow j
      simpa [Nat.ModEq] using h
    have hpow3 : q ^ j % 3 = 1 := by
      have h := hqmod.pow j
      simpa [Nat.ModEq] using h
    have htwo : 2 ∣ q ^ j + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    have hthree : 3 ∣ 2 * q ^ j + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    rcases ha' with rfl | rfl
    · simp only [one_mul] at hab
      have hform : p = q ^ j + 1 := by omega
      have h2p : 2 ∣ p := by rw [hform]; exact htwo
      have h := (Nat.dvd_prime hp).mp h2p
      omega
    · have hform : p = 2 * q ^ j + 1 := by omega
      have h3p : 3 ∣ p := by rw [hform]; exact hthree
      have h := (Nat.dvd_prime hp).mp h3p
      omega

/-- There are no totients of the form twice a positive power of such a prime. -/
theorem not_totient_two_mul_prime_power {q k : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hqmod : q ≡ 1 [MOD 3]) (hk : 0 < k) (m : ℕ) :
    Nat.totient m ≠ 2 * q ^ k := by
  intro hm
  have hsupp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 := by
    intro p hp hpm
    exact prime_with_predecessor_dvd_prime_power hq hq3 hqmod hp
      (Erdos821Necessary.prime_predecessor_dvd_fibre hm hp hpm)
  have hqphi : q ∣ Nat.totient m := by
    rw [hm]
    have hqpow : q ∣ q ^ k := by
      simpa using (Nat.pow_dvd_pow q (show 1 ≤ k by omega))
    exact hqpow.trans (dvd_mul_left (q ^ k) 2)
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

end Erdos821.NonTotients

namespace Erdos821

/-- Every positive power of a prime 1 mod 3, doubled, has an empty totient fiber. -/
theorem g_two_mul_prime_power_eq_zero {q k : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hqmod : q ≡ 1 [MOD 3]) (hk : 0 < k) : g (2 * q ^ k) = 0 := by
  apply (g_eq_zero_iff_empty _).2
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact NonTotients.not_totient_two_mul_prime_power hq hq3 hqmod hk m

/-- A concrete geometric progression of even non-totients. -/
theorem g_two_mul_seven_pow_eq_zero (k : ℕ) (hk : 0 < k) : g (2 * 7 ^ k) = 0 := by
  exact g_two_mul_prime_power_eq_zero (q := 7) (by norm_num) (by norm_num)
    (by norm_num [Nat.ModEq]) hk

end Erdos821

#print axioms Erdos821.NonTotients.not_totient_two_mul_prime_power
#print axioms Erdos821.g_two_mul_prime_power_eq_zero
#print axioms Erdos821.g_two_mul_seven_pow_eq_zero
