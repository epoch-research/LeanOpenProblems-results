import Submission.DescentSupport

/-! # Coprime powerful equal-totient inputs

A structural obstruction; this does not settle the consecutive-totient question.
-/

namespace Erdos1003.PowerfulCoprime

open Erdos1003.Descent

/-- Every prime divisor of a powerful number occurs at least twice. -/
def Powerful (n : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ n → p^2 ∣ n

/-- Two positive, coprime, powerful numbers with equal totients are both 1. -/
theorem equal_totient_coprime_powerful {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (hpx : Powerful x) (hpy : Powerful y)
    (hphi : Nat.totient x = Nat.totient y) : x = 1 ∧ y = 1 := by
  by_contra hn
  have hxy : x*y ≠ 1 := by
    intro heq
    have hh := mul_eq_one.mp heq
    exact hn hh
  obtain ⟨r, hr, hrdiv⟩ := Nat.exists_prime_and_dvd hxy
  let S := (x*y).primeFactors
  have hS : S.Nonempty := ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrdiv, (mul_pos hx hy).ne'⟩⟩
  let p := S.max' hS
  have hpS : p ∈ S := Finset.max'_mem S hS
  have hp : Nat.Prime p := (Nat.mem_primeFactors.mp hpS).1
  have hpdiv : p ∣ x*y := (Nat.mem_primeFactors.mp hpS).2.1
  have hqle : ∀ q ∈ S, q ≤ p := by
    intro q hq
    exact Finset.le_max' S q hq
  rcases hp.dvd_mul.mp hpdiv with hxp | hyp
  · have hpnot : ¬ p ∣ y := by
      intro h
      have hd : p ∣ 1 := by simpa [hc.gcd_eq_one] using Nat.dvd_gcd hxp h
      exact hp.ne_one (Nat.dvd_one.mp hd)
    have hmax : ∀ q ∈ y.primeFactors, q < p := by
      intro q hq
      have hqS : q ∈ S := by
        apply Nat.mem_primeFactors.mpr
        obtain ⟨hqprime, hqdiv, _⟩ := Nat.mem_primeFactors.mp hq
        exact ⟨hqprime, dvd_mul_of_dvd_right hqdiv x, (mul_pos hx hy).ne'⟩
      have hne : q ≠ p := by
        intro heq
        subst q
        exact hpnot (Nat.mem_primeFactors.mp hq).2.1
      have hh := hqle q hqS
      omega
    exact (large_prime_square_not_dvd hy hphi hp hmax) (hpx p hp hxp)
  · have hpnot : ¬ p ∣ x := by
      intro h
      have hd : p ∣ 1 := by simpa [hc.gcd_eq_one] using Nat.dvd_gcd h hyp
      exact hp.ne_one (Nat.dvd_one.mp hd)
    have hmax : ∀ q ∈ x.primeFactors, q < p := by
      intro q hq
      have hqS : q ∈ S := by
        apply Nat.mem_primeFactors.mpr
        obtain ⟨hqprime, hqdiv, _⟩ := Nat.mem_primeFactors.mp hq
        exact ⟨hqprime, dvd_mul_of_dvd_left hqdiv y, (mul_pos hx hy).ne'⟩
      have hne : q ≠ p := by
        intro heq
        subst q
        exact hpnot (Nat.mem_primeFactors.mp hq).2.1
      have hh := hqle q hqS
      omega
    exact (large_prime_square_not_dvd hx hphi.symm hp hmax) (hpy p hp hyp)

/-- Every positive adjacent equal-totient pair contains a prime to exponent one. -/
theorem collision_has_source {n : ℕ} (hn : 0 < n)
    (hphi : Nat.totient n = Nat.totient (n+1)) :
    ∃ p, Nat.Prime p ∧ ((p ∣ n ∧ ¬p^2 ∣ n) ∨ (p ∣ n+1 ∧ ¬p^2 ∣ n+1)) := by
  classical
  by_contra hnone
  have hx : Powerful n := by
    intro p hp hpn
    by_contra hn2
    exact hnone ⟨p, hp, Or.inl ⟨hpn, hn2⟩⟩
  have hy : Powerful (n+1) := by
    intro p hp hpn
    by_contra hn2
    exact hnone ⟨p, hp, Or.inr ⟨hpn, hn2⟩⟩
  have hc : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hh := equal_totient_coprime_powerful hn (by omega : 0 < n+1) hc hx hy hphi
  omega

/-- Every nontrivial fixed power is powerful. -/
theorem powerful_pow (a k : ℕ) (hk : 2 ≤ k) : Powerful (a^k) := by
  intro p hp hpa
  have h1 : p^2 ∣ a^2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpa) 2
  have h2 : a^2 ∣ a^k := pow_dvd_pow a hk
  exact h1.trans h2

#print axioms Erdos1003.PowerfulCoprime.equal_totient_coprime_powerful
#print axioms Erdos1003.PowerfulCoprime.powerful_pow
#print axioms Erdos1003.PowerfulCoprime.collision_has_source
end Erdos1003.PowerfulCoprime
