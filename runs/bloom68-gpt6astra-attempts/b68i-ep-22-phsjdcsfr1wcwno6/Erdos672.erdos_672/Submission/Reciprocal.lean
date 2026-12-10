import Submission.Arithmetic

/-!
# A reciprocal four-term obstruction for even exponents

This is a partial uniform obstruction, not a solution of the full conjecture.
In a primitive progression, a cofactor supported on primes at least the length
is coprime to the remaining product, provided its multiplier is below the length.
Thus a perfect-power product forces that cofactor to be a perfect power.

For a start `n = 12 * t`, the terms at indices `12, 6, 4, 3` have cofactors
`d + t, d + 2*t, d + 3*t, d + 4*t`. If every prime below the length divides `t`,
these cofactors are supported on large primes. A square product would make all
four squares, contradicting `EulerFour.product_four_ne_square`.
-/

namespace Erdos672.Arithmetic

open Finset

/-- A cofactor with only large prime divisors inherits the exponent of the full
product. The proof uses coprime factor extraction, not valuations. -/
theorem cofactor_power_of_large_primes {n d k i r B q l : ℕ}
    (hn : 0 < n) (hl : 0 < l) (hnd : n.Coprime d) (hi : i < k)
    (hr : r < k) (hterm : n + i * d = r * B)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ B → k ≤ p)
    (hprod : apProduct n d k = q ^ l) :
    ∃ u : ℕ, 0 < u ∧ B = u ^ l := by
  have hpos : 0 < r * B := by rw [← hterm]; omega
  have hrpos : 0 < r := Nat.pos_of_ne_zero (by
    intro hz
    simp [hz] at hpos)
  have hBpos : 0 < B := Nat.pos_of_ne_zero (by
    intro hz
    simp [hz] at hpos)
  let R : ℕ := ∏ j ∈ (range k).erase i, (n + j * d)
  have hBr : B.Coprime r := by
    apply Nat.coprime_of_dvd
    intro p hp hpB hpr
    have hkp := hlarge p hp hpB
    have hpr' := Nat.le_of_dvd hrpos hpr
    omega
  have hBR : B.Coprime R := by
    apply Nat.Coprime.prod_right
    intro j hj
    apply Nat.coprime_of_dvd
    intro p hp hpB hpj
    have hpi : p ∣ n + i * d := by
      rw [hterm]
      exact dvd_mul_of_dvd_right hpB r
    have hij := large_prime_unique hnd (hlarge p hp hpB) hi
      (mem_range.mp (mem_erase.mp hj).2) hpi hpj
    exact (mem_erase.mp hj).1 hij.symm
  have hcp : B.Coprime (r * R) := hBr.mul_right hBR
  have heq : B * (r * R) = q ^ l := by
    calc
      B * (r * R) = (n + i * d) * R := by rw [hterm]; ring
      _ = apProduct n d k :=
        mul_prod_erase (range k) (fun j => n + j * d) (mem_range.mpr hi)
      _ = q ^ l := hprod
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd B (r * R)) from Nat.isUnit_iff.mpr hcp) heq
  refine ⟨u, ?_, hu⟩
  apply Nat.pos_of_ne_zero
  intro hz
  simp [hu, hz, zero_pow (ne_of_gt hl)] at hBpos

/-- Small primes dividing a divisor of the start cannot divide any reciprocal
term `d + j * t`, because they would also divide the original step. -/
theorem prime_ge_of_dvd_reciprocal_term {n d t k j p : ℕ}
    (hnd : n.Coprime d) (htn : t ∣ n)
    (hsmall : ∀ p : ℕ, p.Prime → p < k → p ∣ t)
    (hp : p.Prime) (hpB : p ∣ d + j * t) : k ≤ p := by
  by_contra hkp
  have hpt : p ∣ t := hsmall p hp (by omega)
  have hpd : p ∣ d := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpt j)).mp hpB
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hnd (hpt.trans htn) hpd)

/-- For `r * j = 12` with `r < k`, the term at index `r` is
`r * (d + j * t)`, so the reciprocal cofactor inherits any positive exponent. -/
theorem reciprocal_term_power_of_small_primes_dvd {n d t k r j q l : ℕ}
    (hn : 0 < n) (hl : 0 < l) (hnd : n.Coprime d) (hnt : n = 12 * t)
    (hsmall : ∀ p : ℕ, p.Prime → p < k → p ∣ t)
    (hr : r < k) (hrj : r * j = 12) (hprod : apProduct n d k = q ^ l) :
    ∃ u : ℕ, 0 < u ∧ d + j * t = u ^ l := by
  apply cofactor_power_of_large_primes hn hl hnd hr hr (B := d + j * t)
  · calc
      n + r * d = (r * j) * t + r * d := by rw [hrj, hnt]
      _ = r * (d + j * t) := by ring
  · intro p hp hpB
    apply prime_ge_of_dvd_reciprocal_term hnd (j := j) _ hsmall hp hpB
    rw [hnt]
    exact dvd_mul_left t 12
  · exact hprod

/-- Uniform square obstruction when `n = 12 * t` and every prime below the
length divides `t`. No separate positivity assumption on `d` is needed. -/
theorem product_ne_square_of_small_primes_dvd_twelfth {n d k t : ℕ}
    (hn : 0 < n) (hk : 13 ≤ k) (hnd : n.Coprime d) (hnt : n = 12 * t)
    (hsmall : ∀ p : ℕ, p.Prime → p < k → p ∣ t) (q : ℕ) :
    apProduct n d k ≠ q ^ 2 := by
  intro hprod
  have ht : 0 < t := by omega
  have hpower (r j : ℕ) (hr : r < k) (hrj : r * j = 12) :
      ∃ u : ℕ, 0 < u ∧ d + j * t = u ^ 2 :=
    reciprocal_term_power_of_small_primes_dvd hn (by norm_num) hnd hnt hsmall hr hrj hprod
  obtain ⟨a, _, ha⟩ := hpower 12 1 (by omega) (by norm_num)
  obtain ⟨b, _, hb⟩ := hpower 6 2 (by omega) (by norm_num)
  obtain ⟨c, _, hc⟩ := hpower 4 3 (by omega) (by norm_num)
  obtain ⟨e, _, he⟩ := hpower 3 4 (by omega) (by norm_num)
  simp only [one_mul] at ha
  apply EulerFour.product_four_ne_square (d + t) t (a * b * c * e) (by omega) ht
  have hfour : (d + t) * ((d + t) + t) * ((d + t) + 2 * t) *
      ((d + t) + 3 * t) = (d + t) * (d + 2 * t) * (d + 3 * t) * (d + 4 * t) := by
    ring
  rw [hfour, he, hc, hb, ha]
  ring

/-- The same reciprocal obstruction for every even exponent (including zero). -/
theorem product_ne_even_power_of_small_primes_dvd_twelfth {n d k t l : ℕ}
    (hn : 0 < n) (hk : 13 ≤ k) (hnd : n.Coprime d) (hnt : n = 12 * t)
    (hsmall : ∀ p : ℕ, p.Prime → p < k → p ∣ t) (hl : 2 ∣ l) (q : ℕ) :
    apProduct n d k ≠ q ^ l := by
  obtain ⟨s, rfl⟩ := hl
  intro hprod
  apply product_ne_square_of_small_primes_dvd_twelfth hn hk hnd hnt hsmall (q ^ s)
  rw [hprod, mul_comm 2 s, pow_mul]

/-- The product of the primes strictly below `k`. -/
def primorialBelow (k : ℕ) : ℕ :=
  ∏ p ∈ (range k).filter Nat.Prime, p

theorem prime_dvd_primorialBelow {k p : ℕ} (hp : p.Prime) (hpk : p < k) :
    p ∣ primorialBelow k := by
  exact dvd_prod_of_mem (fun p : ℕ => p) (mem_filter.mpr ⟨mem_range.mpr hpk, hp⟩)

/-- **Uniform reciprocal square obstruction.** If `12` times the product of
all primes below `k` divides the positive primitive start, and `k ≥ 13`, the
AP product is not a square. -/
theorem product_ne_square_of_twelve_primorial_dvd_start {n d k : ℕ}
    (hn : 0 < n) (hk : 13 ≤ k) (hnd : n.Coprime d)
    (hdiv : 12 * primorialBelow k ∣ n) (q : ℕ) :
    apProduct n d k ≠ q ^ 2 := by
  obtain ⟨s, hs⟩ := hdiv
  have hnt : n = 12 * (primorialBelow k * s) := by rw [hs, mul_assoc]
  apply product_ne_square_of_small_primes_dvd_twelfth hn hk hnd hnt _ q
  intro p hp hpk
  exact (prime_dvd_primorialBelow hp hpk).trans (dvd_mul_right _ _)

/-- **Uniform reciprocal even-exponent obstruction.** This is a restricted
family of starts, not a proof of the unrestricted Erdős conjecture. -/
theorem product_ne_even_power_of_twelve_primorial_dvd_start {n d k l : ℕ}
    (hn : 0 < n) (hk : 13 ≤ k) (hnd : n.Coprime d)
    (hdiv : 12 * primorialBelow k ∣ n) (hl : 2 ∣ l) (q : ℕ) :
    apProduct n d k ≠ q ^ l := by
  obtain ⟨s, rfl⟩ := hl
  intro hprod
  apply product_ne_square_of_twelve_primorial_dvd_start hn hk hnd hdiv (q ^ s)
  rw [hprod, mul_comm 2 s, pow_mul]

/-- A necessary restriction on the start of any hypothetical even-power
counterexample of length at least `13`. -/
theorem twelve_primorial_not_dvd_start_of_even_power {n d k q l : ℕ}
    (hn : 0 < n) (hk : 13 ≤ k) (hnd : n.Coprime d) (hl : 2 ∣ l)
    (hprod : apProduct n d k = q ^ l) : ¬ 12 * primorialBelow k ∣ n := by
  intro hdiv
  exact product_ne_even_power_of_twelve_primorial_dvd_start hn hk hnd hdiv hl q hprod

end Erdos672.Arithmetic
