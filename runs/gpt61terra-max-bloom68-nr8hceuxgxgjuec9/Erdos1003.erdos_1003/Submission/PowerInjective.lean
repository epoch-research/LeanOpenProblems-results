import Submission.PrimeHeight

/-!
# Totient is injective on fixed nontrivial powers

This structural theorem rules out producing distinct equal-totient inputs by
raising two inputs to the same exponent at least two.  It does not settle the
unrestricted consecutive-totient conjecture.
-/

namespace Erdos1003.PowerInjective

open Erdos1003.PrimeHeight

theorem heightAt_pow (r n k : ℕ) (hn : n ≠ 0) :
    heightAt r (n^k) = k * heightAt r n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, heightAt_mul r (pow_ne_zero k hn) hn, ih]
    simp [Nat.succ_mul]

/-- Equal totients of two fixed positive powers, with exponent at least two,
force the original bases to have identical prime supports. -/
theorem support_eq_of_totient_pow_eq {a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hk : 2 ≤ k)
    (hphi : Nat.totient (a^k) = Nat.totient (b^k)) :
    a.primeFactors = b.primeFactors := by
  ext p
  by_cases hp : Nat.Prime p
  · have hap : p ∈ a.primeFactors ↔ p ∣ a := by
      simp [Nat.mem_primeFactors, hp, ha.ne']
    have hbp : p ∈ b.primeFactors ↔ p ∣ b := by
      simp [Nat.mem_primeFactors, hp, hb.ne']
    rw [hap, hbp]
    have hpa : p ∣ a^k ↔ p ∣ a := by
      constructor
      · exact hp.dvd_of_dvd_pow
      · intro h
        exact dvd_pow h (by omega : k ≠ 0)
    have hpb : p ∣ b^k ↔ p ∣ b := by
      constructor
      · exact hp.dvd_of_dvd_pow
      · intro h
        exact dvd_pow h (by omega : k ≠ 0)
    have hA := heightAt_totient hp (pow_pos ha k)
    have hB := heightAt_totient hp (pow_pos hb k)
    rw [heightAt_pow p a k ha.ne'] at hA
    rw [heightAt_pow p b k hb.ne'] at hB
    rw [hphi] at hA
    simp only [hpa] at hA
    simp only [hpb] at hB
    by_cases h1 : p ∣ a <;> by_cases h2 : p ∣ b
    · simp [h1, h2]
    · simp only [h1, h2, if_true, if_false] at hA hB
      have hh : heightAt p b < heightAt p a := by nlinarith
      have hm := Nat.mul_le_mul_left k (show heightAt p b + 1 ≤ heightAt p a by omega)
      exfalso
      nlinarith
    · simp only [h1, h2, if_true, if_false] at hA hB
      have hh : heightAt p a < heightAt p b := by nlinarith
      have hm := Nat.mul_le_mul_left k (show heightAt p a + 1 ≤ heightAt p b by omega)
      exfalso
      nlinarith
    · simp [h1, h2]
  · simp [Nat.mem_primeFactors, hp]

/-- Euler's totient is injective on the set of k-th powers, for each k≥2. -/
theorem totient_pow_injective {a b k : ℕ} (hk : 2 ≤ k) :
    Nat.totient (a^k) = Nat.totient (b^k) ↔ a = b := by
  constructor
  · intro hphi
    by_cases ha : a = 0
    · subst a
      have hbpow : b^k = 0 := by
        apply Nat.totient_eq_zero.mp
        simpa [zero_pow (by omega : k ≠ 0)] using hphi.symm
      have hb : b = 0 := by
        by_contra hne
        exact pow_ne_zero k hne hbpow
      exact hb.symm
    by_cases hb : b = 0
    · subst b
      have hapow : a^k = 0 := by
        apply Nat.totient_eq_zero.mp
        simpa [zero_pow (by omega : k ≠ 0)] using hphi
      exact (pow_ne_zero k ha hapow).elim
    have hapos : 0 < a := Nat.pos_of_ne_zero ha
    have hbpos : 0 < b := Nat.pos_of_ne_zero hb
    have hsupport := support_eq_of_totient_pow_eq hapos hbpos hk hphi
    have hpowSupport : (a^k).primeFactors = (b^k).primeFactors := by
      rw [Nat.primeFactors_pow a (by omega), Nat.primeFactors_pow b (by omega), hsupport]
    have hrat := normalized_totient_eq_of_support_eq hpowSupport
    rw [hphi] at hrat
    have hpow : b^k = a^k := Nat.mul_left_cancel (Nat.totient_pos.mpr (pow_pos hbpos k)) hrat
    exact (Nat.pow_left_inj (by omega : k ≠ 0)).mp hpow.symm
  · rintro rfl
    rfl

/-- Distinct equal-totient perfect powers must have coprime positive exponents. -/
theorem coprime_exponents_of_distinct_equal_totient_powers {a b k l : ℕ}
    (hk : 0 < k) (_hl : 0 < l) (hne : a^k ≠ b^l)
    (hphi : Nat.totient (a^k) = Nat.totient (b^l)) : k.Coprime l := by
  by_contra hc
  have hgpos : 0 < Nat.gcd k l := Nat.gcd_pos_of_pos_left l hk
  have hgne : Nat.gcd k l ≠ 1 := by
    intro h
    exact hc h
  have hg : 2 ≤ Nat.gcd k l := by omega
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left k l
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right k l
  have hleft : (a^u)^(Nat.gcd k l) = a^k := by
    rw [← pow_mul, Nat.mul_comm u, ← hu]
  have hright : (b^v)^(Nat.gcd k l) = b^l := by
    rw [← pow_mul, Nat.mul_comm v, ← hv]
  have hphi' : Nat.totient ((a^u)^(Nat.gcd k l)) =
      Nat.totient ((b^v)^(Nat.gcd k l)) := by
    rw [hleft, hright]
    exact hphi
  have hbase : a^u = b^v := (totient_pow_injective hg).mp hphi'
  have hpowers : a^k = b^l :=
    hleft.symm.trans ((congrArg (fun z : ℕ => z^(Nat.gcd k l)) hbase).trans hright)
  exact hne hpowers

/-- Raising two consecutive integers to the same exponent at least two
never gives an equal-totient pair. -/
theorem consecutive_powers_have_distinct_totients (n k : ℕ) (hk : 2 ≤ k) :
    Nat.totient (n^k) ≠ Nat.totient ((n+1)^k) := by
  intro heq
  have hn := (totient_pow_injective hk).mp heq
  omega

#print axioms Erdos1003.PowerInjective.heightAt_pow
#print axioms Erdos1003.PowerInjective.support_eq_of_totient_pow_eq
#print axioms Erdos1003.PowerInjective.totient_pow_injective
#print axioms Erdos1003.PowerInjective.coprime_exponents_of_distinct_equal_totient_powers
#print axioms Erdos1003.PowerInjective.consecutive_powers_have_distinct_totients

end Erdos1003.PowerInjective
