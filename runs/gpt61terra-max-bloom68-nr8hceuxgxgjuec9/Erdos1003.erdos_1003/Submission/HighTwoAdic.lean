import FormalConjecturesUtil
import Mathlib.NumberTheory.LucasPrimality

/-!
# A high two-adic totient collision

This file proves an explicit adjacent equal-totient pair with common value
of exact two-adic valuation 39. It also proves a conditional non-clean
two-prime gate, allowing an arbitrary (possibly composite) divisor of the
seed. The required new prime numbers have full Lucas certificates, with the
modular exponent checks reduced by the Lean kernel using binary powering.

The construction is finite: neither an infinite supply of suitable primes
nor unboundedness of the valuation is asserted.
-/

namespace Erdos1003.HighTwoAdic

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A factor supported on an existing divisor of a number scales its totient. -/
theorem totient_mul_of_divisor {a g : ℕ} (hga : g ∣ a) :
    Nat.totient (a * g) = g * Nat.totient a := by
  by_cases hg : g = 0
  · subst g
    simp
  have ht := Nat.totient_gcd_mul_totient_mul a g
  rw [Nat.gcd_eq_right hga] at ht
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hg))
  calc
    Nat.totient g * Nat.totient (a * g) =
        Nat.totient a * Nat.totient g * g := ht
    _ = Nat.totient g * (g * Nat.totient a) := by ac_rfl

/-- A conditional non-clean gate.  `g` need not be prime or squarefree. -/
theorem nonclean_two_prime_gate {g u : ℕ}
    (hg : 2 < g) (hu : 1 < u)
    (hseed : Nat.totient (g*u) = Nat.totient (g*u+1))
    (hp : Nat.Prime (1+(g-1)*u))
    (hq : Nat.Prime (1+(g-1)*(g*u))) :
    Nat.totient ((g*u)*g*(1+(g-1)*u)) =
        g*((g-1)*u)*Nat.totient (g*u) ∧
      Nat.totient ((g*u)*g*(1+(g-1)*u)+1) =
        g*((g-1)*u)*Nat.totient (g*u) := by
  have hga : g - 1 + 1 = g := by omega
  have hpgtg : g < 1+(g-1)*u := by
    have h := Nat.mul_lt_mul_of_pos_left hu (show 0 < g-1 by omega)
    simp only [mul_one] at h
    omega
  have hpgtu : u < 1+(g-1)*u := by
    have h := Nat.mul_lt_mul_of_pos_right (show 1 < g-1 by omega) (show 0 < u by omega)
    simp only [one_mul] at h
    omega
  have hqgt : g*u+1 < 1+(g-1)*(g*u) := by
    have h := Nat.mul_lt_mul_of_pos_right (show 1 < g-1 by omega)
      (show 0 < g*u by positivity)
    simp only [one_mul] at h
    omega
  have hpndg : ¬ (1+(g-1)*u) ∣ g :=
    Nat.not_dvd_of_pos_of_lt (by omega) hpgtg
  have hpndu : ¬ (1+(g-1)*u) ∣ u :=
    Nat.not_dvd_of_pos_of_lt (by omega) hpgtu
  have hpcop : ((g*u)*g).Coprime (1+(g-1)*u) := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    simp only [hp.dvd_mul, not_or]
    exact ⟨⟨hpndg, hpndu⟩, hpndg⟩
  have hqcop : (g*u+1).Coprime (1+(g-1)*(g*u)) := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt (by omega) hqgt
  have hdet : (g*u)*g*(1+(g-1)*u)+1 = (g*u+1)*(1+(g-1)*(g*u)) := by
    have h : (g*u)*g = (g*u) + (g-1)*(g*u) := by
      calc
        (g*u)*g = (g*u)*((g-1)+1) := by rw [hga]
        _ = (g*u)+(g-1)*(g*u) := by ring
    nlinarith [h]
  have hqp : (1+(g-1)*(g*u))-1 = g*((g-1)*u) := by
    have h : (1+(g-1)*(g*u))-1 = (g-1)*(g*u) := by omega
    rw [h]
    ring
  have hleft : Nat.totient ((g*u)*g*(1+(g-1)*u)) =
      g*((g-1)*u)*Nat.totient (g*u) := by
    rw [Nat.totient_mul hpcop,
      totient_mul_of_divisor (show g ∣ g*u by exact dvd_mul_right g u),
      Nat.totient_prime hp]
    have hp' : (1+(g-1)*u)-1 = (g-1)*u := by omega
    rw [hp']
    ring
  have hright : Nat.totient ((g*u)*g*(1+(g-1)*u)+1) =
      g*((g-1)*u)*Nat.totient (g*u) := by
    rw [hdet, Nat.totient_mul hqcop, Nat.totient_prime hq, hqp, ← hseed]
    ring
  exact ⟨hleft, hright⟩

/-- If the seed and selected divisor are odd, a successful gate strictly increases v₂. -/
theorem nonclean_two_prime_gate_valuation {g u : ℕ}
    (hg : 2 < g) (hu : 1 < u) (hgodd : Odd g) (huodd : Odd u)
    (hseed : Nat.totient (g*u) = Nat.totient (g*u+1))
    (hp : Nat.Prime (1+(g-1)*u))
    (hq : Nat.Prime (1+(g-1)*(g*u))) :
    padicValNat 2 (Nat.totient ((g*u)*g*(1+(g-1)*u))) =
       padicValNat 2 (Nat.totient (g*u)) + padicValNat 2 (g-1) ∧
    padicValNat 2 (Nat.totient (g*u)) <
       padicValNat 2 (Nat.totient ((g*u)*g*(1+(g-1)*u))) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hg0 : g ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hsub0 : g-1 ≠ 0 := by omega
  have ht0 : Nat.totient (g*u) ≠ 0 :=
    (Nat.totient_pos.mpr (mul_pos (Nat.pos_of_ne_zero hg0) (Nat.pos_of_ne_zero hu0))).ne'
  have hvg : padicValNat 2 g = 0 := padicValNat.eq_zero_of_not_dvd hgodd.not_two_dvd_nat
  have hvu : padicValNat 2 u = 0 := padicValNat.eq_zero_of_not_dvd huodd.not_two_dvd_nat
  have hv : padicValNat 2 (Nat.totient ((g*u)*g*(1+(g-1)*u))) =
      padicValNat 2 (Nat.totient (g*u)) + padicValNat 2 (g-1) := by
    rw [(nonclean_two_prime_gate hg hu hseed hp hq).1,
      padicValNat.mul (mul_ne_zero hg0 (mul_ne_zero hsub0 hu0)) ht0,
      padicValNat.mul hg0 (mul_ne_zero hsub0 hu0),
      padicValNat.mul hsub0 hu0, hvg, hvu]
    omega
  have hd : (2:ℕ) ∣ g-1 := by
    obtain ⟨t, ht⟩ := hgodd
    exact ⟨t, by omega⟩
  have hpos : 1 ≤ padicValNat 2 (g-1) :=
    (Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2:ℕ) ≠ 1) hsub0).1 (by simpa using hd)
  exact ⟨hv, by omega⟩

/-- Conditional only: an infinite sequence satisfying every prime-pair gate
    hypothesis would force unbounded 2-adic valuations among collisions. -/
theorem infinite_gate_chain_forces_unbounded
    (a g u : ℕ → ℕ)
    (hbase : Nat.totient (a 0) = Nat.totient (a 0+1))
    (hdecomp : ∀ i, a i = g i * u i)
    (hgt : ∀ i, 2 < g i) (hut : ∀ i, 1 < u i)
    (hgodd : ∀ i, Odd (g i)) (huodd : ∀ i, Odd (u i))
    (hp : ∀ i, Nat.Prime (1+(g i-1)*u i))
    (hq : ∀ i, Nat.Prime (1+(g i-1)*a i))
    (hstep : ∀ i, a (i+1) = a i*g i*(1+(g i-1)*u i)) :
    ∀ K : ℕ, ∃ n : ℕ, Nat.totient n = Nat.totient (n+1) ∧
      K ≤ padicValNat 2 (Nat.totient n) := by
  have hcollision (i : ℕ) : Nat.totient (a i) = Nat.totient (a i+1) := by
    induction i with
    | zero => exact hbase
    | succ i hi =>
      have hseed : Nat.totient (g i*u i) = Nat.totient (g i*u i+1) := by
        rw [← hdecomp i]
        exact hi
      have hq' : Nat.Prime (1+(g i-1)*(g i*u i)) := by
        rw [← hdecomp i]
        exact hq i
      have hh := nonclean_two_prime_gate (hgt i) (hut i) hseed (hp i) hq'
      have heq := hh.1.trans hh.2.symm
      rw [hstep i, hdecomp i]
      exact heq
  have hval (i : ℕ) : padicValNat 2 (Nat.totient (a i)) <
      padicValNat 2 (Nat.totient (a (i+1))) := by
    have hseed : Nat.totient (g i*u i) = Nat.totient (g i*u i+1) := by
      rw [← hdecomp i]
      exact hcollision i
    have hq' : Nat.Prime (1+(g i-1)*(g i*u i)) := by
      rw [← hdecomp i]
      exact hq i
    have hh := nonclean_two_prime_gate_valuation (hgt i) (hut i)
      (hgodd i) (huodd i) hseed (hp i) hq'
    rw [hstep i, hdecomp i]
    exact hh.2
  have hlower (i : ℕ) : i ≤ padicValNat 2 (Nat.totient (a i)) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i hi =>
      have h := hval i
      omega
  intro K
  exact ⟨a K, hcollision K, hlower K⟩

/-- Binary powering; its specification makes the modular checks kernel-checked. -/
private def fpow {α : Type} [Monoid α] (a : α) (n : ℕ) : α :=
  if n = 0 then 1 else (fpow a (n/2))^2 * a^(n%2)
termination_by n
decreasing_by omega

private theorem fpow_eq {α : Type} [Monoid α] (a : α) (n : ℕ) : fpow a n = a^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [fpow]
    split
    next h => subst n; simp
    next h =>
      rw [ih (n/2) (by omega), ← pow_mul, ← pow_add]
      congr 1
      omega

/-- Full Lucas certificate, with base 17, for 65521. -/
theorem lucas_65521 :
    (17 : ZMod 65521)^(65521-1) = 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ 65521-1 →
        (17 : ZMod 65521)^((65521-1)/r) ≠ 1 := by
  constructor
  · rw [← fpow_eq]
    decide +kernel
  · intro r hr hd
    have h : r ∣ (2:ℕ)^4 * 3^2 * 5 * 7 * 13 := hd
    simp only [hr.dvd_mul, hr.prime.dvd_pow_iff_dvd (by norm_num : (4:ℕ) ≠ 0),
      hr.prime.dvd_pow_iff_dvd (by norm_num : (2:ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)] at h
    rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      (rw [← fpow_eq]; decide +kernel)

theorem prime_65521 : Nat.Prime 65521 :=
  lucas_primality 65521 (17 : ZMod 65521) lucas_65521.1 lucas_65521.2

/-- Full Lucas certificate, with base 23, for the seed's even-side prime. -/
theorem lucas_268369921 :
    (23 : ZMod 268369921)^(268369921-1) = 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ 268369921-1 →
        (23 : ZMod 268369921)^((268369921-1)/r) ≠ 1 := by
  constructor
  · rw [← fpow_eq]
    decide +kernel
  · intro r hr hd
    have h : r ∣ (2:ℕ)^16 * 3^2 * 5 * 7 * 13 := hd
    simp only [hr.dvd_mul, hr.prime.dvd_pow_iff_dvd (by norm_num : (16:ℕ) ≠ 0),
      hr.prime.dvd_pow_iff_dvd (by norm_num : (2:ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)] at h
    rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      (rw [← fpow_eq]; decide +kernel)

theorem prime_268369921 : Nat.Prime 268369921 :=
  lucas_primality 268369921 (23 : ZMod 268369921) lucas_268369921.1 lucas_268369921.2

/-- Full Lucas certificate, with base 19, for the new odd-side prime. -/
theorem lucas_4293918721 :
    (19 : ZMod 4293918721)^(4293918721-1) = 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ 4293918721-1 →
        (19 : ZMod 4293918721)^((4293918721-1)/r) ≠ 1 := by
  constructor
  · rw [← fpow_eq]
    decide +kernel
  · intro r hr hd
    have h : r ∣ (2:ℕ)^20 * 3^2 * 5 * 7 * 13 := hd
    simp only [hr.dvd_mul, hr.prime.dvd_pow_iff_dvd (by norm_num : (20:ℕ) ≠ 0),
      hr.prime.dvd_pow_iff_dvd (by norm_num : (2:ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)] at h
    rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      (rw [← fpow_eq]; decide +kernel)

theorem prime_4293918721 : Nat.Prime 4293918721 :=
  lucas_primality 4293918721 (19 : ZMod 4293918721) lucas_4293918721.1 lucas_4293918721.2

/-- Full Lucas certificate, with base 31, for the new even-side prime. -/
theorem lucas_1229182535891681281 :
    (31 : ZMod 1229182535891681281)^(1229182535891681281-1) = 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ 1229182535891681281-1 →
        (31 : ZMod 1229182535891681281)^((1229182535891681281-1)/r) ≠ 1 := by
  constructor
  · rw [← fpow_eq]
    decide +kernel
  · intro r hr hd
    have h : r ∣ (2:ℕ)^20 * 3^2 * 5 * 7 * 13 * 17 * 257 * 65521 := hd
    simp only [hr.dvd_mul, hr.prime.dvd_pow_iff_dvd (by norm_num : (20:ℕ) ≠ 0),
      hr.prime.dvd_pow_iff_dvd (by norm_num : (2:ℕ) ≠ 0),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 257),
      Nat.prime_dvd_prime_iff_eq hr prime_65521] at h
    rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
      (rw [← fpow_eq]; decide +kernel)

theorem prime_1229182535891681281 : Nat.Prime 1229182535891681281 :=
  lucas_primality 1229182535891681281 (31 : ZMod 1229182535891681281)
    lucas_1229182535891681281.1 lucas_1229182535891681281.2

/- ## Exact factorization and determinant data -/

/-- Every prime appearing in the displayed factorizations is certified. -/
theorem factor_primes :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧
    Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 257 ∧ Nat.Prime 65521 ∧
    Nat.Prime 268369921 ∧ Nat.Prime 4293918721 ∧
    Nat.Prime 1229182535891681281 := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, prime_65521, prime_268369921,
    prime_4293918721, prime_1229182535891681281⟩

/-- Complete prime factorizations of the seed, its successor, and the divisor `g`. -/
theorem seed_factorizations :
    (4293918735 : ℕ) = 3*5*17*257*65521 ∧
    (4293918736 : ℕ) = 2^4*268369921 ∧
    (286261249 : ℕ) = 17*257*65521 ∧
    (286261249 : ℕ)-1 = 2^20*3*7*13 := by
  norm_num

/-- Predecessor factorizations used in all four Lucas certificates. -/
theorem prime_predecessor_factorizations :
    (65521 : ℕ)-1 = 2^4*3^2*5*7*13 ∧
    (268369921 : ℕ)-1 = 2^16*3^2*5*7*13 ∧
    (4293918721 : ℕ)-1 = 2^20*3^2*5*7*13 ∧
    (1229182535891681281 : ℕ)-1 = 2^20*3^2*5*7*13*17*257*65521 := by
  norm_num

/-- Complete factorizations of the two lifted inputs and their common totient. -/
theorem lifted_factorizations :
    (5278009920829282719026380815 : ℕ) =
      3*5*17^2*257^2*65521^2*4293918721 ∧
    (5278009920829282719026380816 : ℕ) =
      2^4*268369921*1229182535891681281 ∧
    (2146959360 : ℕ) = 2^19*3^2*5*7*13 ∧
    (2639004950581181070232780800 : ℕ) =
      2^39*3^4*5^2*7^2*13^2*17*257*65521 := by
  norm_num

/-- The numerical gate identities and gcds.  The last gcd shows the left
    multiplier is genuinely non-clean, not coprime to the seed. -/
theorem gate_arithmetic :
    (4293918735 : ℕ) = 286261249*15 ∧
    (4293918721 : ℕ) = 1+(286261249-1)*15 ∧
    (1229182535891681281 : ℕ) = 1+(286261249-1)*4293918735 ∧
    (1229182535891681281 : ℕ)-1 = 286261249*(4293918721-1) ∧
    (5278009920829282719026380815 : ℕ) = 4293918735*286261249*4293918721 ∧
    (5278009920829282719026380815 : ℕ)+1 =
      (4293918735+1)*1229182535891681281 ∧
    Nat.Coprime (4293918735*286261249) 4293918721 ∧
    Nat.Coprime (4293918735+1) 1229182535891681281 ∧
    Nat.gcd 4293918735 (286261249*4293918721) = 286261249 := by
  norm_num [Nat.Coprime]

/- ## Totients and exact valuation -/

/-- Left seed totient, computed from its complete prime factorization. -/
theorem seed_totient_left : Nat.totient 4293918735 = 2146959360 := by
  rw [show (4293918735 : ℕ) = ((3*5*17)*257)*65521 by norm_num,
    Nat.totient_mul (by norm_num [Nat.Coprime] : (3*5*17*257 : ℕ).Coprime 65521),
    Nat.totient_mul (by norm_num [Nat.Coprime] : (3*5*17 : ℕ).Coprime 257),
    Nat.totient_mul (by norm_num [Nat.Coprime] : (3*5 : ℕ).Coprime 17),
    Nat.totient_mul (by norm_num [Nat.Coprime] : (3 : ℕ).Coprime 5),
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime (by norm_num : Nat.Prime 17),
    Nat.totient_prime (by norm_num : Nat.Prime 257),
    Nat.totient_prime prime_65521]

/-- Right seed totient, computed independently from its prime factorization. -/
theorem seed_totient_right : Nat.totient 4293918736 = 2146959360 := by
  have h16 : Nat.totient ((2 : ℕ)^4) = 8 := by decide +kernel
  rw [show (4293918736 : ℕ) = 2^4*268369921 by norm_num,
    Nat.totient_mul (by norm_num [Nat.Coprime] : ((2 : ℕ)^4).Coprime 268369921),
    h16, Nat.totient_prime prime_268369921]

/-- Exact seed collision, including its common value and 2-adic valuation. -/
theorem seed_collision :
    Nat.totient 4293918735 = 2146959360 ∧
    Nat.totient (4293918735+1) = 2146959360 ∧
    padicValNat 2 (Nat.totient 4293918735) = 19 := by
  refine ⟨seed_totient_left, ?_, ?_⟩
  · exact seed_totient_right
  · rw [seed_totient_left]
    decide +kernel

/-- The left lifted totient; the overlap with the composite divisor is handled
    by `totient_mul_of_divisor`, not by a false coprimality assertion. -/
theorem lifted_totient_left :
    Nat.totient 5278009920829282719026380815 = 2639004950581181070232780800 := by
  rw [show (5278009920829282719026380815 : ℕ) =
      (4293918735*286261249)*4293918721 by norm_num,
    Nat.totient_mul (by norm_num [Nat.Coprime] :
      (4293918735*286261249 : ℕ).Coprime 4293918721),
    totient_mul_of_divisor (by norm_num : (286261249 : ℕ) ∣ 4293918735),
    seed_totient_left, Nat.totient_prime prime_4293918721]

/-- The right lifted totient, independently computed from the seed and `q`. -/
theorem lifted_totient_right :
    Nat.totient 5278009920829282719026380816 = 2639004950581181070232780800 := by
  rw [show (5278009920829282719026380816 : ℕ) =
      4293918736*1229182535891681281 by norm_num,
    Nat.totient_mul (by norm_num [Nat.Coprime] :
      (4293918736 : ℕ).Coprime 1229182535891681281),
    seed_totient_right, Nat.totient_prime prime_1229182535891681281]

/-- The general gate also yields the concrete collision. -/
theorem collision_via_gate :
    Nat.totient 5278009920829282719026380815 =
      Nat.totient (5278009920829282719026380815+1) := by
  have hs : Nat.totient (286261249*15) = Nat.totient (286261249*15+1) := by
    change Nat.totient 4293918735 = Nat.totient 4293918736
    exact seed_totient_left.trans seed_totient_right.symm
  have hp : Nat.Prime (1+(286261249-1)*15) := by
    change Nat.Prime 4293918721
    exact prime_4293918721
  have hq : Nat.Prime (1+(286261249-1)*(286261249*15)) := by
    change Nat.Prime 1229182535891681281
    exact prime_1229182535891681281
  have h := nonclean_two_prime_gate (g := 286261249) (u := 15)
    (by norm_num) (by norm_num) hs hp hq
  have hc := h.1.trans h.2.symm
  change Nat.totient 5278009920829282719026380815 =
      Nat.totient (5278009920829282719026380815+1) at hc
  exact hc

/-- The displayed common value has precisely 39 factors of two. -/
theorem common_value_two_adic :
    padicValNat 2 2639004950581181070232780800 = 39 ∧
    (2 : ℕ)^39 ∣ 2639004950581181070232780800 ∧
    ¬ (2 : ℕ)^40 ∣ 2639004950581181070232780800 := by
  constructor
  · decide +kernel
  constructor <;> norm_num

/-- Fully explicit collision, common value, and exact two-adic valuation. -/
theorem high_two_adic_collision :
    Nat.totient 5278009920829282719026380815 = 2639004950581181070232780800 ∧
    Nat.totient (5278009920829282719026380815+1) = 2639004950581181070232780800 ∧
    padicValNat 2 (Nat.totient 5278009920829282719026380815) = 39 ∧
    padicValNat 2 (Nat.totient (5278009920829282719026380815+1)) = 39 ∧
    (2 : ℕ)^39 ∣ Nat.totient 5278009920829282719026380815 ∧
    ¬ (2 : ℕ)^40 ∣ Nat.totient 5278009920829282719026380815 := by
  refine ⟨lifted_totient_left, lifted_totient_right, ?_, ?_, ?_, ?_⟩
  · rw [lifted_totient_left]
    exact common_value_two_adic.1
  · change padicValNat 2 (Nat.totient 5278009920829282719026380816) = 39
    rw [lifted_totient_right]
    exact common_value_two_adic.1
  · rw [lifted_totient_left]
    exact common_value_two_adic.2.1
  · rw [lifted_totient_left]
    exact common_value_two_adic.2.2

/-- An explicit witness to the failure of the proposed bound 31. -/
theorem exists_collision_v2_39 :
    ∃ n : ℕ, Nat.totient n = Nat.totient (n+1) ∧
      padicValNat 2 (Nat.totient n) = 39 := by
  refine ⟨5278009920829282719026380815, collision_via_gate, ?_⟩
  exact high_two_adic_collision.2.2.1

/-- No unrestricted upper bound of 31 can hold for collision totients. -/
theorem no_unrestricted_bound_31 :
    ¬ ∀ n : ℕ, Nat.totient n = Nat.totient (n+1) →
      padicValNat 2 (Nat.totient n) ≤ 31 := by
  intro h
  obtain ⟨n, hc, hv⟩ := exists_collision_v2_39
  have hb := h n hc
  rw [hv] at hb
  omega

/- ## Exhaustive follow-up for this one gate form

The factorization of `highN` yields 2·2·3·3·3·2 = 216 divisor
candidates. The finite check tests each proper candidate with base-2
Fermat congruences using the same verified binary power. A failed
congruence proves compositeness; passing one is never treated as proof of
primality. The enumeration excludes only the two trivial endpoints.
-/

private def highN : ℕ := 5278009920829282719026380815
private def divisorCandidate (i : Fin 2) (j : Fin 2) (k l m : Fin 3) (s : Fin 2) : ℕ :=
  3^(i.val) * 5^(j.val) * 17^(k.val) * 257^(l.val) * 65521^(m.val) * 4293918721^(s.val)
private def fermatFailed (x : ℕ) : Prop :=
  fpow (2 : ZMod x) (x-1) ≠ 1
private instance (x : ℕ) : Decidable (fermatFailed x) := inferInstanceAs (Decidable (fpow (2 : ZMod x) (x-1) ≠ 1))

private theorem all_divisor_candidates_blocked :
  ∀ (i : Fin 2) (j : Fin 2) (k l m : Fin 3) (s : Fin 2),
    let g := divisorCandidate i j k l m s
    let u := highN / g
    (2 < g ∧ 1 < u) →
      fermatFailed (1+(g-1)*u) ∨ fermatFailed (1+(g-1)*highN) := by
  decide +kernel

private theorem high_divisor_complete {g : ℕ} (hg : g ∣ highN) :
    ∃ (i : Fin 2) (j : Fin 2) (k l m : Fin 3) (s : Fin 2),
      g = divisorCandidate i j k l m s := by
  have hf : highN = (3:ℕ)^1 * 5^1 * 17^2 * 257^2 * 65521^2 * 4293918721^1 := by
    norm_num [highN]
  rw [hf] at hg
  rcases Nat.dvd_mul.mp hg with ⟨d12345, d6, h12345, h6, rfl⟩
  rcases Nat.dvd_mul.mp h12345 with ⟨d1234, d5, h1234, h5, rfl⟩
  rcases Nat.dvd_mul.mp h1234 with ⟨d123, d4, h123, h4, rfl⟩
  rcases Nat.dvd_mul.mp h123 with ⟨d12, d3, h12, h3, rfl⟩
  rcases Nat.dvd_mul.mp h12 with ⟨d1, d2, h1, h2, rfl⟩
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp h1
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp h2
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp h3
  obtain ⟨l, hl, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 257)).mp h4
  obtain ⟨m, hm, rfl⟩ := (Nat.dvd_prime_pow prime_65521).mp h5
  obtain ⟨s, hs, rfl⟩ := (Nat.dvd_prime_pow prime_4293918721).mp h6
  exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩, ⟨l, by omega⟩,
    ⟨m, by omega⟩, ⟨s, by omega⟩, rfl⟩

private theorem prime_passes_two {x : ℕ} (hx : Nat.Prime x) (hgt : 2 < x) :
    fpow (2 : ZMod x) (x-1) = 1 := by
  rw [fpow_eq]
  let : Fact x.Prime := ⟨hx⟩
  apply ZMod.pow_card_sub_one_eq_one
  have hnot : ¬ x ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) hgt
  change ((2 : ℕ) : ZMod x) ≠ 0
  exact fun h => hnot ((ZMod.natCast_eq_zero_iff 2 x).mp h)

/-- The specific collision admits no further prime-pair gate of the same
    normal non-clean form. This does not exclude other kinds of lifts. -/
theorem no_successor_two_prime_gate {g u : ℕ}
    (hg : 2 < g) (hu : 1 < u)
    (hdecomp : g*u = 5278009920829282719026380815) :
    ¬ (Nat.Prime (1+(g-1)*u) ∧ Nat.Prime (1+(g-1)*(g*u))) := by
  intro ⟨hp, hq⟩
  have hd : g ∣ highN := by
    change g ∣ 5278009920829282719026380815
    rw [← hdecomp]
    exact dvd_mul_right g u
  obtain ⟨i,j,k,l,m,s,hg_def⟩ := high_divisor_complete hd
  have hu_def : u = highN / g := by
    have he : highN = g*u := hdecomp.symm
    rw [he, Nat.mul_div_cancel_left u (by omega)]
  have ht := all_divisor_candidates_blocked i j k l m s
  dsimp only at ht
  rw [← hg_def, ← hu_def] at ht
  have hf := ht ⟨hg, hu⟩
  have hpgt : 2 < 1+(g-1)*u := by
    have h := Nat.mul_lt_mul_of_pos_left hu (show 0 < g-1 by omega)
    simp only [mul_one] at h
    omega
  have hqgt : 2 < 1+(g-1)*highN := by
    have hpos : 0 < highN := by norm_num [highN]
    have h := Nat.mul_lt_mul_of_pos_right (show 1 < g-1 by omega) hpos
    simp only [one_mul] at h
    omega
  have hq' : Nat.Prime (1+(g-1)*highN) := by
    change Nat.Prime (1+(g-1)*5278009920829282719026380815)
    rw [← hdecomp]
    exact hq
  rcases hf with hfail | hfail
  · exact hfail (prime_passes_two hp hpgt)
  · exact hfail (prime_passes_two hq' hqgt)


/- ## A related finite Fermat-prefix test

In ordinary arithmetic, put `k = 2^m`, `K = 2^k - 1`,
`r = 2^k + 1 - 2^v`, and `s = 2^(2*k-v) - 2^k + 1`. For `1 ≤ v < k`,
`K*r + 1 = 2^v*s`. If `r,s` are prime and `r ∤ K`, the seed is a
collision exactly when `φ(K) = 2^(k-1)`: the even-side totient is
`2^(k-1)*(r-1)`, and the odd-side totient is `φ(K)*(r-1)`. For `m ≥ 2`,
we have `r > K/2`, so `r ∣ K` would force `r = K`, which is composite.
Thus, in this range, the prime-pair hypothesis implies `r ∤ K`.

The product of the first `m` Fermat numbers is `K`. They are pairwise
coprime, so the displayed totient equality holds exactly when all of them
are prime. This particular template cannot continue past `m=5`, since
`F_5 = 641*6700417` is composite. The theorem below also checks that the
last possible prefix, `k=32`, has no prime pair for any allowed `v`.
The general equivalence in this paragraph is an ordinary argument, not a
Lean theorem in this file; the finite obstruction and the factorization of
`F_5` are kernel checked. More generally, a prime divisor `ℓ` of `F_j` has
`ord_ℓ(2) = 2^(j+1)`, so `2^(j+1) ∣ ℓ-1`. That gives high-valuation
primes, but does not put them in a collision seed or force the two gate
primality conditions. No claim about other constructions is made.
-/

private def prefix32R (v : ℕ) : ℕ := (2:ℕ)^32 + 1 - 2^v
private def prefix32S (v : ℕ) : ℕ := (2:ℕ)^(64-v) - 2^32 + 1

private theorem prefix32_table : ∀ v : Fin 31,
    fermatFailed (prefix32R (v.val+1)) ∨ fermatFailed (prefix32S (v.val+1)) := by
  decide +kernel

/-- The specified Fermat-prefix prime-pair seed template yields no seed for
    `k=32`.  This finite fact says nothing about other constructions. -/
theorem fermat_prefix_32_no_prime_pair {v : ℕ} (hv1 : 1 ≤ v) (hv32 : v < 32) :
    ¬ (Nat.Prime ((2:ℕ)^32 + 1 - 2^v) ∧
       Nat.Prime ((2:ℕ)^(64-v) - 2^32 + 1)) := by
  intro ⟨hr, hs⟩
  have hrgt : 2 < prefix32R v := by
    interval_cases v <;> norm_num [prefix32R]
  have hsgt : 2 < prefix32S v := by
    interval_cases v <;> norm_num [prefix32S]
  have h := prefix32_table ⟨v-1, by omega⟩
  dsimp only at h
  have hv : v-1+1 = v := by omega
  rw [hv] at h
  change Nat.Prime (prefix32R v) at hr
  change Nat.Prime (prefix32S v) at hs
  rcases h with hf | hf
  · exact hf (prime_passes_two hr hrgt)
  · exact hf (prime_passes_two hs hsgt)

/-- The sixth Fermat number is composite, so full prime prefixes stop. -/
theorem fermat_five_is_composite : ¬ Nat.Prime ((2 : ℕ)^32 + 1) := by
  rw [show (2 : ℕ)^32 + 1 = 641*6700417 by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

#print axioms Erdos1003.HighTwoAdic.totient_mul_of_divisor
#print axioms Erdos1003.HighTwoAdic.nonclean_two_prime_gate
#print axioms Erdos1003.HighTwoAdic.nonclean_two_prime_gate_valuation
#print axioms Erdos1003.HighTwoAdic.infinite_gate_chain_forces_unbounded
#print axioms Erdos1003.HighTwoAdic.lucas_65521
#print axioms Erdos1003.HighTwoAdic.lucas_268369921
#print axioms Erdos1003.HighTwoAdic.lucas_4293918721
#print axioms Erdos1003.HighTwoAdic.lucas_1229182535891681281
#print axioms Erdos1003.HighTwoAdic.prime_65521
#print axioms Erdos1003.HighTwoAdic.prime_268369921
#print axioms Erdos1003.HighTwoAdic.prime_4293918721
#print axioms Erdos1003.HighTwoAdic.prime_1229182535891681281
#print axioms Erdos1003.HighTwoAdic.factor_primes
#print axioms Erdos1003.HighTwoAdic.seed_factorizations
#print axioms Erdos1003.HighTwoAdic.prime_predecessor_factorizations
#print axioms Erdos1003.HighTwoAdic.lifted_factorizations
#print axioms Erdos1003.HighTwoAdic.gate_arithmetic
#print axioms Erdos1003.HighTwoAdic.seed_collision
#print axioms Erdos1003.HighTwoAdic.lifted_totient_left
#print axioms Erdos1003.HighTwoAdic.lifted_totient_right
#print axioms Erdos1003.HighTwoAdic.collision_via_gate
#print axioms Erdos1003.HighTwoAdic.common_value_two_adic
#print axioms Erdos1003.HighTwoAdic.high_two_adic_collision
#print axioms Erdos1003.HighTwoAdic.exists_collision_v2_39
#print axioms Erdos1003.HighTwoAdic.no_unrestricted_bound_31
#print axioms Erdos1003.HighTwoAdic.no_successor_two_prime_gate
#print axioms Erdos1003.HighTwoAdic.fermat_prefix_32_no_prime_pair
#print axioms Erdos1003.HighTwoAdic.fermat_five_is_composite

end Erdos1003.HighTwoAdic
