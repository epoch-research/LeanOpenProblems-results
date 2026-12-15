import Submission.Erdos672KernelBounds
import Submission.Erdos672Attack
import Submission.ConcordantDescent
import Submission.ExploreAP
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.Wilson
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Small common differences in Erdős 672

For positive `n,d`, `gcd n d = 1`, `d ≤ 2`, `k ≥ 4`, and every even
exponent (including zero), this file proves that the progression product is
not a power in each of the following **unconditional** length families:

* every `4 ≤ k ≤ 1000`;
* every prime `k`;
* every `k` for which `k+1` is prime and `3 mod 4`.

There are arbitrarily large composite lengths in the last family. More
prime-successor lengths are covered when the exponent is sufficiently
divisible; see `small_steps_prime_successor_power_odd_quotient`. The results
are also stated for the exact finset/set AP formulation of `Submission.Spec`.

The general height theorem is used for lengths at least five, and Euler's
four-factor theorem handles length four. A hypothetical even-power product
with `d ≤ 2` has **no prime divisor at least its length**. Bertrand handles
small starting terms; finite prime-chain certificates and the height bound
handle the bounded lengths. Wilson's theorem handles the prime-successor
family. All finite certificates are checked by Lean.

No Sylvester--Schur theorem is assumed or proved here. In particular, the
unrestricted small-step claim for composite lengths beyond the displayed
families remains open in this file.
-/

open scoped BigOperators

namespace Erdos672SmallSteps

/-- An even power is a square, including the zeroth power. -/
theorem even_power_is_square {l q : ℕ} (hl : 2 ∣ l) :
    ∃ r : ℕ, q^l = r^2 := by
  obtain ⟨t, rfl⟩ := hl
  refine ⟨q^t, ?_⟩
  simp only [← pow_mul, Nat.mul_comm]

/-- If a prime at least as large as the length divides a term of a primitive
square-product progression, its square divides that term. No height estimate
or restriction on the difference is required. -/
theorem large_prime_sq_dvd_term_of_square_product {n d k i p q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hi : i < k)
    (hp : p.Prime) (hpk : k ≤ p) (hpi : p ∣ n+i*d)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    p^2 ∣ n+i*d := by
  by_contra hnot
  exact (Erdos672Attack.ap_prod_ne_pow_of_large_singleton hn hcop hi hp hpk
    hpi hnot 2 (by omega) q) hprod

/-- General large-prime versus height inequality. It is a necessary condition
for a primitive square-product progression, not a large-prime existence claim. -/
theorem large_prime_height_inequality {n d k i p q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk : 5 ≤ k)
    (hi : i < k) (hp : p.Prime) (hpk : k ≤ p) (hpi : p ∣ n+i*d)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    4*p^2 < (k-1)^2*d^2 + 4*(k-1)*d := by
  have hs := large_prime_sq_dvd_term_of_square_product hn hcop hi hp hpk hpi hprod
  have hle : p^2 ≤ n+i*d := Nat.le_of_dvd (by positivity) hs
  have hi' : i ≤ k-1 := by omega
  have hterm := Nat.mul_le_mul_right d hi'
  have hheight := Erdos672KernelBounds.height_of_square_product hn hd hcop hk hprod
  nlinarith

/-- In steps one and two, the last term of any primitive square-product
progression of length at least five is strictly less than the square of the
length. This is a direct consequence of the global height bound. -/
theorem last_term_lt_length_sq_of_square_product {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 5 ≤ k)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    n+(k-1)*d < k^2 := by
  have hheight := Erdos672KernelBounds.height_of_square_product hn hd hcop hk hprod
  have hd_sq : d^2 ≤ 4 := by nlinarith
  have hmul := Nat.mul_le_mul_left ((k-1)^2) hd_sq
  have hnlt : n < (k-1)^2 := by nlinarith
  have hdlast := Nat.mul_le_mul_left (k-1) hd2
  have hk1 : k-1+1 = k := by omega
  nlinarith

/-- A square product with positive step at most two cannot have a prime
factor `p ≥ k`. The strict inequality in the conclusion is intentional: this
is slightly stronger than merely excluding `p > k`. -/
theorem prime_dvd_product_lt_length_of_square {n d k q p : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 5 ≤ k)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2)
    (hp : p.Prime) (hdiv : p ∣ ∏ j ∈ Finset.range k, (n+j*d)) : p < k := by
  by_contra hnot
  have hpk : k ≤ p := by omega
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp hdiv
  have hi' : i < k := Finset.mem_range.mp hi
  have hs := large_prime_sq_dvd_term_of_square_product hn hcop hi' hp hpk hpi hprod
  have hsq : p^2 ≤ n+i*d := Nat.le_of_dvd (by positivity) hs
  have hi_le : i ≤ k-1 := by omega
  have hterm := Nat.mul_le_mul_right d hi_le
  have hlast := last_term_lt_length_sq_of_square_product hn hd hd2 hcop hk hprod
  have hpsq := Nat.pow_le_pow_left hpk 2
  omega

/-- The length-four case and the height theorem combine: for any even exponent,
a primitive positive progression of difference at most two and length at
least four has no prime divisor at least the length if its product is that
power. -/
theorem prime_dvd_product_lt_length_of_even_power {n d k l q p : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ∣ l)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^l)
    (hp : p.Prime) (hdiv : p ∣ ∏ j ∈ Finset.range k, (n+j*d)) : p < k := by
  by_cases h4 : k = 4
  · subst k
    exact False.elim (((ExploreAP.erdos_formula_iff 4 l).mp
      (ConcordantDescent.erdos672_four_even l hl) n hn d hd hcop q) hprod)
  · obtain ⟨r, hr⟩ := even_power_is_square (q := q) hl
    exact prime_dvd_product_lt_length_of_square (q := r) hn hd hd2 hcop (by omega)
      (hprod.trans hr) hp hdiv

/-- A large prime in a term is an unconditional obstruction to *every even
exponent* for the two allowed differences, including length four. -/
theorem no_even_power_of_large_prime {n d k l i p : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ∣ l)
    (hi : i < k) (hp : p.Prime) (hpk : k ≤ p) (hpi : p ∣ n+i*d) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  intro hprod
  have hdiv : p ∣ ∏ j ∈ Finset.range k, (n+j*d) :=
    hpi.trans (Finset.dvd_prod_of_mem (fun j => n+j*d) (Finset.mem_range.mpr hi))
  have hp_lt := prime_dvd_product_lt_length_of_even_power hn hd hd2 hcop hk hl hprod hp hdiv
  omega

/-- For step one, Bertrand handles the complete region `n ≤ k`, for all
nontrivial exponents (not just even ones). -/
theorem consecutive_small_initial {n k l : ℕ}
    (hn : 0 < n) (hk : 4 ≤ k) (hnk : n ≤ k)
    (hl : 1 < l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*1)) ≠ q^l :=
  Erdos672Attack.consecutive_initial_le_length hn (by omega) hnk l hl q

/-- For step two, Bertrand handles `n ≤ 2k-1` when `n` is odd, for all
nontrivial exponents. -/
theorem odd_small_initial {n k l : ℕ}
    (hn : 0 < n) (hodd : n % 2 = 1) (hk : 4 ≤ k) (hnk : n ≤ 2*k-1)
    (hl : 1 < l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*2)) ≠ q^l :=
  Erdos672Attack.odd_progression_initial_le_twice_length hn hodd (by omega) hnk l hl q

/-- The preceding Bertrand region also excludes the zeroth power and hence
literally every even exponent. -/
theorem small_initial_no_even_power {n d k l : ℕ}
    (hn : 0 < n) (hk : 4 ≤ k) (hl : 2 ∣ l)
    (hregion : (d = 1 ∧ n ≤ k) ∨ (d = 2 ∧ n % 2 = 1 ∧ n ≤ 2*k-1))
    (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  intro hprod
  obtain ⟨r, hr⟩ := even_power_is_square (q := q) hl
  have hsq := hprod.trans hr
  rcases hregion with ⟨rfl, hnle⟩ | ⟨rfl, hodd, hnle⟩
  · exact consecutive_small_initial hn hk hnle (by omega) r hsq
  · exact odd_small_initial hn hodd hk hnle (by omega) r hsq

/-- A clean reduction of the small-step case to a prime-divisor assertion.
The hypothesis is explicit: the required prime must actually exist. -/
theorem small_step_even_of_large_prime_property {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ∣ l)
    (hlarge : ∃ i < k, ∃ p, p.Prime ∧ k ≤ p ∧ p ∣ n+i*d) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  obtain ⟨i, hi, p, hp, hpk, hpi⟩ := hlarge
  exact no_even_power_of_large_prime hn hd hd2 hcop hk hl hi hp hpk hpi q

/-- A computable witness search over the prime factors of individual terms.
The returned Boolean is connected to primality and divisibility below. -/
def largePrimeFound (k n d : ℕ) : Bool :=
  (List.range k).any fun i => (n+i*d).primeFactorsList.any fun p => decide (k ≤ p)

/-- Soundness of the finite large-prime search. -/
theorem largePrimeFound_sound {k n d : ℕ} (h : largePrimeFound k n d = true) :
    ∃ i < k, ∃ p, p.Prime ∧ k ≤ p ∧ p ∣ n+i*d := by
  obtain ⟨i, hi, hf⟩ := List.any_eq_true.mp h
  obtain ⟨p, hp, hpk⟩ := List.any_eq_true.mp hf
  exact ⟨i, List.mem_range.mp hi, p, Nat.prime_of_mem_primeFactorsList hp,
    of_decide_eq_true hpk, Nat.dvd_of_mem_primeFactorsList hp⟩

/-- All non-Bertrand cases inside the height bound are searched for a prime
at least as large as the length. This finite Boolean is not a postulate. -/
def largePrimeCertificate (k d : ℕ) : Bool :=
  (List.range ((k-1)^2)).all fun n =>
    if 0 < n ∧ n.gcd d = 1 ∧ (if d = 1 then k < n else 2*k-1 < n) ∧
        4*n < (k-1)^2*d^2 then largePrimeFound k n d else true

/-- The certificate is sound for the entire infinite family of starting
values: Bertrand handles small `n`, and the global height bound handles large
`n`. It asserts no unchecked property of the search itself. -/
theorem no_even_power_of_length_certificate {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ∣ l)
    (hcert : largePrimeCertificate k d = true) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  intro hprod
  by_cases h4 : k = 4
  · subst k
    exact ((ExploreAP.erdos_formula_iff 4 l).mp
      (ConcordantDescent.erdos672_four_even l hl) n hn d hd hcop q) hprod
  have hk5 : 5 ≤ k := by omega
  have hheight := Erdos672KernelBounds.height_of_even_power hn hd hcop hk5 hl hprod
  have hnlt : n < (k-1)^2 := by
    have hd_sq : d^2 ≤ 4 := by nlinarith
    have hmul := Nat.mul_le_mul_left ((k-1)^2) hd_sq
    nlinarith
  have hd12 : d = 1 ∨ d = 2 := by omega
  have hbig : (if d = 1 then k < n else 2*k-1 < n) := by
    rcases hd12 with rfl | rfl
    · simp only [ite_true]
      by_contra hh
      have hh' : n ≤ k := by omega
      exact (small_initial_no_even_power hn hk hl (Or.inl ⟨rfl, hh'⟩) q) hprod
    · simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
      by_contra hh
      have hh' : n ≤ 2*k-1 := by omega
      have hodd : n % 2 = 1 := by
        have hc : n.Coprime 2 := hcop
        exact Nat.odd_iff.mp (Nat.coprime_two_right.mp hc)
      exact (small_initial_no_even_power hn hk hl (Or.inr ⟨rfl, hodd, hh'⟩) q) hprod
  have hfound : largePrimeFound k n d = true := by
    have hc := (List.all_eq_true.mp hcert) n (List.mem_range.mpr hnlt)
    rw [if_pos ⟨hn, hcop, hbig, hheight⟩] at hc
    exact hc
  exact (small_step_even_of_large_prime_property hn hd hd2 hcop hk hl
    (largePrimeFound_sound hfound) q) hprod

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
/-- A first kernel-checked finite family of large-prime certificates. -/
theorem certificates_to_fifty :
    (List.range 51).all (fun k => if 5 ≤ k then
      largePrimeCertificate k 1 && largePrimeCertificate k 2 else true) = true := by
  decide +kernel

/-- Unconditional even-power exclusion for both step sizes and every starting
value at lengths `4 ≤ k ≤ 50`. -/
theorem small_steps_even_to_fifty {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hk50 : k ≤ 50) (hl : 2 ∣ l)
    (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  by_cases h4 : k = 4
  · subst k
    exact (ExploreAP.erdos_formula_iff 4 l).mp
      (ConcordantDescent.erdos672_four_even l hl) n hn d hd hcop q
  have hk5 : 5 ≤ k := by omega
  have hc := (List.all_eq_true.mp certificates_to_fifty) k (List.mem_range.mpr (by omega))
  simp only [if_pos hk5, Bool.and_eq_true] at hc
  have hcert : largePrimeCertificate k d = true := by
    have hd12 : d = 1 ∨ d = 2 := by omega
    rcases hd12 with rfl | rfl
    · exact hc.1
    · exact hc.2
  exact no_even_power_of_length_certificate hn hd hd2 hcop hk hl hcert q


/-- A finite list of primes with consecutive gaps at most `g`.  The order of
entries need not be assumed: the coverage proof needs only the gap bound. -/
def primeChain (g : ℕ) : List ℕ → Bool
  | [] => false
  | [p] => decide p.Prime
  | p :: q :: rest => decide p.Prime && (decide (q ≤ p+g) && primeChain g (q :: rest))

/-- The first element of a certified nonempty prime chain is prime. -/
theorem primeChain_first {g p : ℕ} {ps : List ℕ}
    (hc : primeChain g (p :: ps) = true) : p.Prime := by
  cases ps with
  | nil => simpa [primeChain] using hc
  | cons q rest =>
    simp only [primeChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1

/-- A prime chain covers every integer from its first to its last entry by a
prime in `[n,n+g)`. This lemma is independent of the particular certificate. -/
theorem primeChain_covers (g : ℕ) (hg : 0 < g) (ps : List ℕ) (p : ℕ)
    (hc : primeChain g (p :: ps) = true) (n : ℕ) (hfirst : p ≤ n)
    (hlast : n ≤ (p :: ps).getLast (by simp)) :
    ∃ r, r.Prime ∧ n ≤ r ∧ r < n+g := by
  induction ps generalizing p with
  | nil =>
    have hp : p.Prime := primeChain_first hc
    have hn : n = p := by simpa using Nat.le_antisymm hlast hfirst
    exact ⟨p, hp, by omega, by omega⟩
  | cons q rest ih =>
    have hc' : p.Prime ∧ q ≤ p+g ∧ primeChain g (q :: rest) = true := by
      simpa only [primeChain, Bool.and_eq_true, decide_eq_true_eq] using hc
    by_cases hnp : n = p
    · exact ⟨p, hc'.1, by omega, by omega⟩
    · by_cases hnq : n ≤ q
      · exact ⟨q, primeChain_first hc'.2.2, hnq, by omega⟩
      · apply ih q hc'.2.2 (by omega)
        simpa only [List.getLast_cons_cons] using hlast

/-- If a prime chain covers `n` and its gap is at most the length, a
primitive progression with step one or two has a prime term at least `k`.
This is a conditional arithmetic lemma, not a global prime-gap assertion. -/
theorem prime_term_of_primeChain {n d k g a : ℕ} {ps : List ℕ}
    (_hk : 4 ≤ k) (hnk : k < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hg : 0 < g) (hspan : g ≤ k) (hfirst : a ≤ k)
    (hlast : n ≤ (a :: ps).getLast (by simp)) (hc : primeChain g (a :: ps) = true) :
    ∃ i < k, (n+i*d).Prime ∧ k ≤ n+i*d := by
  obtain ⟨p, hpprime, hnp, hpupper⟩ :=
    primeChain_covers g hg ps a hc n (by omega) hlast
  have hpk : k ≤ p := by omega
  have hp_lt : p < n+k := by omega
  have hd12 : d = 1 ∨ d = 2 := by omega
  rcases hd12 with rfl | rfl
  · let i := p-n
    have hi : i < k := by dsimp [i]; omega
    have hieq : n+i*1 = p := by dsimp [i]; omega
    refine ⟨i, hi, ?_, ?_⟩
    · rw [hieq]; exact hpprime
    · rw [hieq]; exact hpk
  · have hnodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop)
    have hpodd : p % 2 = 1 := by
      rcases hpprime.eq_two_or_odd with htwo | hodd
      · omega
      · exact hodd
    let i := (p-n)/2
    have hi : i < k := by dsimp [i]; omega
    have hieq : n+i*2 = p := by dsimp [i]; omega
    refine ⟨i, hi, ?_, ?_⟩
    · rw [hieq]; exact hpprime
    · rw [hieq]; exact hpk

/-- A checked prime chain plus the global height inequality establishes the
small-step even-power case over all starting values for the specified length.
All chain endpoints and gap restrictions are explicit. -/
theorem no_even_power_of_primeChain {n d k l g a : ℕ} {ps : List ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2) (hcop : n.gcd d = 1)
    (hk : 5 ≤ k) (hl : 2 ∣ l) (hg : 0 < g) (hspan : g ≤ k) (hfirst : a ≤ k)
    (hcover : (k-1)^2 ≤ (a :: ps).getLast (by simp))
    (hc : primeChain g (a :: ps) = true) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  intro hprod
  have hheight := Erdos672KernelBounds.height_of_even_power hn hd hcop hk hl hprod
  have hnlt : n < (k-1)^2 := by
    have hd_sq : d^2 ≤ 4 := by nlinarith
    have hmul := Nat.mul_le_mul_left ((k-1)^2) hd_sq
    nlinarith
  by_cases hsmall : n ≤ k
  · have hregion : (d = 1 ∧ n ≤ k) ∨
        (d = 2 ∧ n % 2 = 1 ∧ n ≤ 2*k-1) := by
      have hd12 : d = 1 ∨ d = 2 := by omega
      rcases hd12 with rfl | rfl
      · exact Or.inl ⟨rfl, hsmall⟩
      · have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop)
        exact Or.inr ⟨rfl, hodd, by omega⟩
    exact (small_initial_no_even_power hn (by omega) hl hregion q) hprod
  · have hnk : k < n := by omega
    obtain ⟨i, hi, hp, hpk⟩ := prime_term_of_primeChain (by omega) hnk hd hd2 hcop
      hg hspan hfirst (Nat.le_of_lt (hnlt.trans_le hcover)) hc
    exact (no_even_power_of_large_prime hn hd hd2 hcop (by omega) hl hi hp hpk dvd_rfl q) hprod

/-- An explicit prime ladder for a bounded interval; no primality claims are
trusted from the construction of this list. -/
def ladder100Tail : List ℕ := [
  47, 97, 139, 181, 229, 277, 317, 367, 409, 457, 503, 547,
  593, 643, 691, 739, 787, 829, 877, 919, 967, 1013, 1063, 1109,
  1153, 1201, 1249, 1297, 1327, 1373, 1423, 1471, 1511, 1559, 1609, 1657,
  1699, 1747, 1789, 1831, 1879, 1913, 1951, 1999, 2039, 2089, 2137, 2179,
  2221, 2269, 2311, 2357, 2399, 2447, 2477, 2521, 2557, 2593, 2633, 2683,
  2731, 2777, 2819, 2861, 2909, 2957, 3001, 3049, 3089, 3137, 3187, 3229,
  3271, 3319, 3361, 3407, 3457, 3499, 3547, 3593, 3643, 3691, 3739, 3779,
  3823, 3863, 3911, 3947, 3989, 4027, 4073, 4111, 4159, 4201, 4243, 4289,
  4339, 4373, 4423, 4463, 4513, 4561, 4603, 4651, 4691, 4733, 4783, 4831,
  4877, 4919, 4969, 5011, 5059, 5107, 5153, 5197, 5237, 5281, 5323, 5351,
  5399, 5449, 5483, 5531, 5581, 5623, 5669, 5717, 5749, 5791, 5839, 5881,
  5927, 5953, 5987, 6037, 6079, 6121, 6163, 6211, 6257, 6301, 6343, 6389,
  6427, 6473, 6521, 6571, 6619, 6661, 6709, 6737, 6781, 6829, 6871, 6917,
  6967, 7013, 7057, 7103, 7151, 7193, 7243, 7283, 7333, 7369, 7417, 7459,
  7507, 7549, 7591, 7639, 7687, 7727, 7759, 7793, 7841, 7883, 7933, 7963,
  8011, 8059, 8101, 8147, 8191, 8237, 8287, 8329, 8377, 8423, 8467, 8513,
  8563, 8609, 8647, 8693, 8741, 8783, 8831, 8867, 8893, 8941, 8971, 9013,
  9059, 9109, 9157, 9203, 9241, 9283, 9323, 9371, 9421, 9467, 9511, 9551,
  9601, 9649, 9697, 9743, 9791, 9839]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
/-- Every entry is prime and every adjacent gap is at most fifty. -/
theorem ladder100_checked : primeChain 50 (2 :: ladder100Tail) = true := by
  simp only [ladder100Tail, primeChain, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

/-- The prime ladder reaches the height range for all lengths through 100. -/
theorem ladder100_last : 9801 ≤ (2 :: ladder100Tail).getLast (by simp) := by
  decide +kernel

/-- Unconditional small-step even-power exclusion for every positive starting
term and every length `4 ≤ k ≤ 100`. -/
theorem small_steps_even_to_hundred {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hk100 : k ≤ 100) (hl : 2 ∣ l)
    (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  by_cases hk50 : k ≤ 50
  · exact small_steps_even_to_fifty hn hd hd2 hcop hk hk50 hl q
  · apply no_even_power_of_primeChain (g := 50) (a := 2) (ps := ladder100Tail)
      hn hd hd2 hcop (by omega) hl (by decide) (by omega) (by omega) ?_
      ladder100_checked q
    have hpow := Nat.pow_le_pow_left (show k-1 ≤ 99 by omega) 2
    have h99 : (99 : ℕ)^2 = 9801 := by norm_num
    rw [h99] at hpow
    exact hpow.trans ladder100_last

/-- Every residue class occurs in a primitive progression of `p` terms.
In particular there is a term divisible by `p`; `p` need not be prime. -/
theorem exists_term_divisible_of_coprime_step {n d p : ℕ}
    (hp : 0 < p) (hcop : d.Coprime p) : ∃ i < p, p ∣ n+i*d := by
  let : NeZero p := ⟨hp.ne'⟩
  have hu : IsUnit (d : ZMod p) := (ZMod.isUnit_iff_coprime d p).2 hcop
  have hcancel : ((↑hu.unit⁻¹ : ZMod p) * (d : ZMod p)) = 1 := by
    calc
      (↑hu.unit⁻¹ : ZMod p) * (d : ZMod p) = ↑hu.unit⁻¹ * ↑hu.unit :=
        congrArg (fun y : ZMod p => ↑hu.unit⁻¹ * y) hu.unit_spec.symm
      _ = 1 := Units.inv_mul hu.unit
  let x : ZMod p := -(n : ZMod p) * ↑hu.unit⁻¹
  let i := x.val
  have hi : i < p := ZMod.val_lt x
  have hcast : (i : ZMod p) = x := ZMod.natCast_zmod_val x
  have heq : ((n+i*d : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, hcast]
    dsimp only [x]
    rw [mul_assoc, hcancel, mul_one, add_neg_cancel]
  exact ⟨i, hi, (ZMod.natCast_eq_zero_iff (n+i*d) p).mp heq⟩

/-- **Unbounded prime-length case.** For every prime length `k ≥ 5`, every
positive primitive progression with step one or two has a product which is not
an even power. The prime `k` itself must divide one term, and the global
height bound then rules out the square of that prime. -/
theorem small_steps_even_prime_length {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2) (hcop : n.gcd d = 1)
    (hk : 4 ≤ k) (hkprime : k.Prime) (hl : 2 ∣ l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  have hdk : d < k := by omega
  have hcopdk : d.Coprime k :=
    ((hkprime.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hd hdk)).symm
  obtain ⟨i, hi, hdiv⟩ := exists_term_divisible_of_coprime_step (n := n) hkprime.pos hcopdk
  exact no_even_power_of_large_prime hn hd hd2 hcop hk hl hi hkprime le_rfl hdiv q

/-- A larger explicit prime ladder, verified below using `norm_num`, for the
height range through length 200. -/
def ladder200Tail : List ℕ := [
  101, 199, 293, 389, 487, 587, 683, 773, 863, 953, 1051, 1151,
  1249, 1327, 1427, 1523, 1621, 1721, 1811, 1907, 2003, 2099, 2179, 2273,
  2371, 2467, 2557, 2657, 2753, 2851, 2939, 3037, 3137, 3229, 3329, 3413,
  3511, 3607, 3701, 3797, 3889, 3989, 4079, 4177, 4273, 4373, 4463, 4561,
  4657, 4751, 4831, 4931, 5023, 5119, 5209, 5309, 5407, 5507, 5591, 5689,
  5783, 5881, 5981, 6079, 6173, 6271, 6367, 6451, 6551, 6637, 6737, 6833,
  6917, 7013, 7109, 7207, 7307, 7393, 7489, 7589, 7687, 7759, 7853, 7951,
  8039, 8123, 8221, 8317, 8389, 8467, 8563, 8663, 8761, 8861, 8951, 9049,
  9137, 9227, 9323, 9421, 9521, 9619, 9719, 9817, 9907, 10007, 10103, 10193,
  10289, 10369, 10463, 10559, 10657, 10753, 10853, 10949, 11047, 11131, 11213, 11311,
  11411, 11503, 11597, 11689, 11789, 11887, 11987, 12073, 12163, 12263, 12347, 12437,
  12527, 12619, 12713, 12809, 12907, 13007, 13103, 13187, 13267, 13367, 13463, 13553,
  13649, 13729, 13829, 13921, 14011, 14107, 14207, 14303, 14401, 14489, 14563, 14657,
  14753, 14851, 14951, 15031, 15131, 15227, 15319, 15413, 15511, 15607, 15683, 15773,
  15859, 15959, 16057, 16141, 16231, 16319, 16417, 16493, 16573, 16673, 16763, 16843,
  16943, 17041, 17137, 17231, 17327, 17419, 17519, 17609, 17707, 17807, 17903, 17989,
  18089, 18181, 18269, 18367, 18461, 18553, 18637, 18731, 18803, 18899, 18979, 19079,
  19163, 19259, 19333, 19433, 19531, 19609, 19709, 19801, 19891, 19991, 20089, 20183,
  20269, 20369, 20443, 20543, 20641, 20731, 20809, 20903, 21001, 21101, 21193, 21283,
  21383, 21481, 21577, 21673, 21773, 21871, 21961, 22051, 22147, 22247, 22343, 22441,
  22541, 22639, 22739, 22817, 22907, 23003, 23099, 23197, 23297, 23371, 23459, 23557,
  23633, 23719, 23819, 23917, 24007, 24107, 24203, 24281, 24379, 24473, 24571, 24671,
  24767, 24859, 24953, 25037, 25127, 25219, 25309, 25409, 25471, 25561, 25657, 25747,
  25847, 25943, 26041, 26141, 26237, 26321, 26417, 26513, 26597, 26693, 26783, 26881,
  26981, 27077, 27143, 27241, 27337, 27437, 27529, 27617, 27701, 27799, 27893, 27983,
  28081, 28181, 28279, 28351, 28447, 28547, 28643, 28729, 28817, 28909, 29009, 29101,
  29201, 29297, 29389, 29483, 29581, 29671, 29761, 29851, 29947, 30047, 30139, 30223,
  30323, 30403, 30497, 30593, 30689, 30781, 30881, 30977, 31069, 31159, 31259, 31357,
  31397, 31489, 31583, 31667, 31751, 31849, 31907, 32003, 32099, 32191, 32261, 32359,
  32443, 32537, 32633, 32719, 32803, 32887, 32987, 33083, 33181, 33247, 33347, 33427,
  33521, 33619, 33713, 33811, 33911, 33997, 34061, 34159, 34259, 34351, 34439, 34537,
  34631, 34729, 34819, 34919, 34981, 35081, 35171, 35267, 35363, 35461, 35543, 35617,
  35677, 35771, 35869, 35969, 36067, 36161, 36251, 36343, 36433, 36529, 36629, 36721,
  36821, 36919, 37019, 37117, 37217, 37313, 37409, 37507, 37607, 37699, 37799, 37897,
  37997, 38083, 38183, 38281, 38377, 38461, 38561, 38653, 38749, 38839, 38933, 39023,
  39119, 39217, 39317, 39409, 39509, 39607]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
/-- Every entry is prime and every adjacent gap is at most 100. -/
theorem ladder200_checked : primeChain 100 (2 :: ladder200Tail) = true := by
  simp only [ladder200Tail, primeChain, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

set_option maxRecDepth 65536 in
/-- The ladder reaches the height range for all lengths up to 200. -/
theorem ladder200_last : 39601 ≤ (2 :: ladder200Tail).getLast (by simp) := by
  decide +kernel

/-- Unconditional small-step even-power exclusion for every positive starting
term and every length `4 ≤ k ≤ 200`. -/
theorem small_steps_even_to_two_hundred {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hk200 : k ≤ 200) (hl : 2 ∣ l)
    (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  by_cases hk100 : k ≤ 100
  · exact small_steps_even_to_hundred hn hd hd2 hcop hk hk100 hl q
  · apply no_even_power_of_primeChain (g := 100) (a := 2) (ps := ladder200Tail)
      hn hd hd2 hcop (by omega) hl (by decide) (by omega) (by omega) ?_
      ladder200_checked q
    have hpow := Nat.pow_le_pow_left (show k-1 ≤ 199 by omega) 2
    have h199 : (199 : ℕ)^2 = 39601 := by norm_num
    rw [h199] at hpow
    exact hpow.trans ladder200_last

/-- Wilson and Fermat: if `p = k+1` is prime, `0 < d < p`, and the
initial term is congruent to `d` modulo `p`, then the progression product is
`-1` modulo `p`. This lemma itself has no small-step or power hypothesis. -/
theorem product_cast_eq_neg_one_of_residue {n d k : ℕ}
    (hp : (k+1).Prime) (hd : 0 < d) (hdk : d < k+1)
    (hmod : (n : ZMod (k+1)) = (d : ZMod (k+1))) :
    ((∏ j ∈ Finset.range k, (n+j*d) : ℕ) : ZMod (k+1)) = -1 := by
  let : Fact (k+1).Prime := ⟨hp⟩
  have hd0 : (d : ZMod (k+1)) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hd hdk) ((ZMod.natCast_eq_zero_iff d (k+1)).mp h)
  have hfermat : (d : ZMod (k+1))^k = 1 := by
    simpa using ZMod.pow_card_sub_one_eq_one hd0
  have hWilson : (k.factorial : ZMod (k+1)) = -1 := by
    simpa using ZMod.wilsons_lemma (k+1)
  calc
    ((∏ j ∈ Finset.range k, (n+j*d) : ℕ) : ZMod (k+1)) =
        ∏ j ∈ Finset.range k, ((n+j*d : ℕ) : ZMod (k+1)) := by rw [Nat.cast_prod]
    _ = ∏ j ∈ Finset.range k, ((d : ZMod (k+1)) * ((j+1 : ℕ) : ZMod (k+1))) := by
      apply Finset.prod_congr rfl
      intro j hj
      push_cast
      rw [hmod]
      ring
    _ = (d : ZMod (k+1))^k * (k.factorial : ZMod (k+1)) := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_range, ← Nat.cast_prod,
        Finset.prod_range_add_one_eq_factorial]
    _ = -1 := by rw [hfermat, hWilson]; simp

/-- If the only multiple of `k+1` occurs at index `k`, the initial term is
congruent to the common difference modulo `k+1`. -/
theorem residue_of_next_term_dvd {n d k : ℕ} (hdiv : k+1 ∣ n+k*d) :
    (n : ZMod (k+1)) = (d : ZMod (k+1)) := by
  have hz : ((n+k*d : ℕ) : ZMod (k+1)) = 0 :=
    (ZMod.natCast_eq_zero_iff (n+k*d) (k+1)).2 hdiv
  have hkcast : (k : ZMod (k+1)) = -1 := by
    have h := ZMod.natCast_self (k+1)
    rw [Nat.cast_add, Nat.cast_one] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [Nat.cast_add, Nat.cast_mul, hkcast] at hz
  simpa only [neg_one_mul, add_neg_eq_zero] using hz

/-- **Unbounded even composite-length family.** If `k+1` is prime and is
`3 mod 4`, all primitive progressions of steps one and two have non-square
products and hence no even power. Either `k+1` divides a term (contradicting
the global height bound), or Wilson's theorem makes the product `-1 mod
(k+1)`, which is nonsquare. -/
theorem small_steps_even_prime_successor_three_mod_four {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2) (hcop : n.gcd d = 1)
    (hk : 4 ≤ k) (hp : (k+1).Prime) (hpmod : (k+1) % 4 = 3)
    (hl : 2 ∣ l) (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  have hdk : d < k+1 := by omega
  have hcopdp : d.Coprime (k+1) :=
    ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hd hdk)).symm
  obtain ⟨i, hip, hdiv⟩ := exists_term_divisible_of_coprime_step (n := n) hp.pos hcopdp
  by_cases hi : i < k
  · exact no_even_power_of_large_prime hn hd hd2 hcop hk hl hi hp (by omega) hdiv q
  · have hik : i = k := by omega
    subst i
    intro hprod
    have hmod := residue_of_next_term_dvd hdiv
    have hcast := product_cast_eq_neg_one_of_residue hp hd hdk hmod
    obtain ⟨r, hr⟩ := even_power_is_square (q := q) hl
    have hsq : (∏ j ∈ Finset.range k, (n+j*d)) = r^2 := hprod.trans hr
    have hsquare : IsSquare (-1 : ZMod (k+1)) := by
      apply (isSquare_iff_exists_sq _).mpr
      refine ⟨(r : ZMod (k+1)), ?_⟩
      calc
        (-1 : ZMod (k+1)) = ((∏ j ∈ Finset.range k, (n+j*d) : ℕ) : ZMod (k+1)) :=
          hcast.symm
        _ = (r : ZMod (k+1))^2 := by rw [hsq, Nat.cast_pow]
    let : Fact (k+1).Prime := ⟨hp⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsquare) hpmod

set_option maxRecDepth 65536 in
/-- An explicit prime ladder for the height range through length 500. -/
def ladder500Tail : List ℕ := [
  199, 397, 593, 787, 983, 1181, 1381, 1579, 1777, 1973, 2161, 2357,
  2557, 2753, 2953, 3137, 3331, 3529, 3727, 3923, 4111, 4297, 4493, 4691,
  4889, 5087, 5281, 5479, 5669, 5869, 6067, 6263, 6451, 6637, 6833, 7027,
  7219, 7417, 7607, 7793, 7993, 8191, 8389, 8581, 8779, 8971, 9161, 9349,
  9547, 9743, 9941, 10141, 10337, 10531, 10729, 10909, 11093, 11287, 11483, 11681,
  11867, 12049, 12241, 12437, 12637, 12829, 13009, 13187, 13381, 13577, 13763, 13963,
  14159, 14347, 14543, 14741, 14939, 15139, 15331, 15527, 15727, 15923, 16111, 16301,
  16493, 16693, 16889, 17077, 17257, 17449, 17627, 17827, 18013, 18211, 18401, 18593,
  18793, 18979, 19163, 19333, 19531, 19727, 19927, 20123, 20323, 20521, 20719, 20903,
  21101, 21283, 21481, 21673, 21871, 22067, 22259, 22453, 22651, 22817, 23017, 23209,
  23399, 23599, 23789, 23981, 24181, 24379, 24571, 24767, 24967, 25163, 25357, 25541,
  25741, 25939, 26119, 26317, 26513, 26713, 26903, 27103, 27299, 27487, 27673, 27851,
  28051, 28229, 28429, 28627, 28817, 29017, 29209, 29401, 29599, 29789, 29989, 30187,
  30367, 30559, 30757, 30949, 31147, 31337, 31531, 31729, 31907, 32099, 32299, 32497,
  32693, 32887, 33083, 33247, 33427, 33623, 33811, 33997, 34183, 34381, 34549, 34747,
  34939, 35129, 35327, 35527, 35677, 35869, 36067, 36263, 36457, 36653, 36847, 37039,
  37223, 37423, 37619, 37813, 38011, 38201, 38393, 38593, 38791, 38977, 39163, 39359,
  39551, 39749, 39937, 40129, 40289, 40487, 40639, 40829, 41023, 41221, 41413, 41611,
  41809, 41999, 42197, 42397, 42589, 42787, 42979, 43177, 43331, 43517, 43717, 43913,
  44111, 44293, 44491, 44687, 44887, 45083, 45281, 45481, 45677, 45869, 46061, 46261,
  46457, 46649, 46831, 47017, 47207, 47407, 47599, 47797, 47981, 48179, 48371, 48571,
  48767, 48953, 49139, 49339, 49537, 49727, 49927, 50123, 50321, 50513, 50707, 50893,
  51071, 51263, 51461, 51659, 51859, 52057, 52253, 52453, 52639, 52837, 53017, 53201,
  53401, 53597, 53791, 53987, 54181, 54377, 54577, 54773, 54973, 55171, 55351, 55547,
  55733, 55933, 56131, 56311, 56509, 56701, 56897, 57097, 57287, 57487, 57679, 57859,
  58057, 58243, 58441, 58631, 58831, 59029, 59221, 59419, 59617, 59809, 59999, 60169,
  60353, 60539, 60737, 60937, 61129, 61297, 61493, 61687, 61879, 62071, 62233, 62423,
  62617, 62801, 62989, 63179, 63377, 63577, 63773, 63949, 64123, 64319, 64513, 64709,
  64901, 65101, 65293, 65479, 65677, 65867, 66067, 66239, 66431, 66629, 66821, 67021,
  67219, 67411, 67607, 67807, 67993, 68171, 68371, 68567, 68767, 68963, 69163, 69341,
  69539, 69739, 69931, 70123, 70321, 70507, 70687, 70879, 71069, 71263, 71453, 71647,
  71843, 72043, 72229, 72421, 72617, 72817, 73013, 73189, 73387, 73583, 73783, 73973,
  74167, 74363, 74561, 74761, 74959, 75149, 75347, 75541, 75731, 75931, 76129, 76303,
  76493, 76679, 76873, 77069, 77269, 77447, 77647, 77839, 78031, 78229, 78427, 78623,
  78823, 78989, 79187, 79379, 79579, 79777, 79973, 80173, 80369, 80567, 80761, 80953,
  81131, 81331, 81527, 81727, 81919, 82073, 82267, 82463, 82657, 82847, 83047, 83243,
  83443, 83641, 83833, 84017, 84211, 84407, 84589, 84787, 84979, 85159, 85333, 85531,
  85717, 85909, 86083, 86269, 86467, 86629, 86813, 87013, 87211, 87407, 87589, 87767,
  87961, 88129, 88327, 88523, 88721, 88919, 89119, 89317, 89513, 89689, 89867, 90067,
  90263, 90439, 90631, 90823, 91019, 91199, 91397, 91591, 91781, 91969, 92153, 92353,
  92551, 92737, 92927, 93113, 93307, 93503, 93703, 93901, 94099, 94291, 94483, 94651,
  94849, 95027, 95219, 95419, 95617, 95813, 96013, 96211, 96401, 96601, 96799, 96997,
  97187, 97387, 97583, 97777, 97973, 98143, 98327, 98519, 98717, 98911, 99109, 99289,
  99487, 99679, 99877, 100069, 100267, 100459, 100649, 100847, 101027, 101221, 101419, 101611,
  101807, 102001, 102199, 102397, 102593, 102793, 102983, 103183, 103357, 103553, 103723, 103919,
  104119, 104311, 104491, 104683, 104879, 105071, 105269, 105467, 105667, 105863, 106033, 106219,
  106417, 106591, 106787, 106979, 107171, 107357, 107509, 107699, 107897, 108089, 108289, 108463,
  108649, 108827, 109013, 109211, 109397, 109597, 109793, 109987, 110183, 110359, 110557, 110753,
  110951, 111149, 111347, 111539, 111733, 111919, 112111, 112303, 112501, 112691, 112877, 113063,
  113233, 113417, 113591, 113783, 113983, 114167, 114343, 114493, 114691, 114889, 115079, 115279,
  115471, 115663, 115861, 116047, 116243, 116443, 116639, 116833, 117023, 117223, 117413, 117577,
  117773, 117973, 118171, 118369, 118549, 118747, 118931, 119131, 119321, 119513, 119701, 119891,
  120091, 120283, 120473, 120671, 120871, 121067, 121267, 121453, 121637, 121789, 121967, 122167,
  122363, 122561, 122761, 122957, 123143, 123341, 123527, 123727, 123923, 124123, 124309, 124493,
  124693, 124853, 125053, 125243, 125441, 125641, 125821, 126019, 126211, 126397, 126583, 126781,
  126967, 127163, 127363, 127549, 127747, 127931, 128119, 128311, 128509, 128693, 128879, 129061,
  129229, 129419, 129607, 129803, 130003, 130201, 130399, 130589, 130787, 130987, 131171, 131371,
  131561, 131759, 131959, 132157, 132347, 132547, 132739, 132929, 133121, 133321, 133519, 133717,
  133877, 134077, 134269, 134443, 134639, 134839, 135029, 135221, 135409, 135607, 135799, 135979,
  136177, 136373, 136573, 136769, 136963, 137153, 137353, 137537, 137737, 137933, 138113, 138311,
  138511, 138683, 138883, 139079, 139273, 139459, 139627, 139813, 140009, 140207, 140407, 140603,
  140797, 140989, 141181, 141371, 141551, 141731, 141931, 142123, 142319, 142501, 142699, 142897,
  143093, 143291, 143489, 143687, 143881, 144073, 144271, 144461, 144659, 144847, 145043, 145219,
  145417, 145603, 145799, 145991, 146191, 146389, 146581, 146777, 146977, 147163, 147353, 147551,
  147743, 147937, 148123, 148303, 148501, 148693, 148891, 149087, 149287, 149459, 149629, 149827,
  150011, 150211, 150407, 150607, 150797, 150991, 151189, 151381, 151579, 151771, 151969, 152147,
  152311, 152501, 152681, 152879, 153077, 153277, 153469, 153649, 153841, 154027, 154213, 154409,
  154591, 154789, 154981, 155171, 155371, 155569, 155747, 155921, 156119, 156319, 156511, 156707,
  156901, 157081, 157279, 157477, 157669, 157867, 158047, 158243, 158443, 158633, 158803, 158993,
  159193, 159389, 159589, 159787, 159979, 160169, 160367, 160553, 160753, 160933, 161123, 161323,
  161521, 161717, 161911, 162109, 162293, 162493, 162691, 162889, 163063, 163259, 163433, 163633,
  163819, 164011, 164209, 164387, 164587, 164771, 164963, 165161, 165349, 165541, 165721, 165901,
  166099, 166297, 166487, 166679, 166871, 167071, 167269, 167449, 167641, 167809, 167987, 168151,
  168347, 168541, 168737, 168937, 169129, 169327, 169523, 169709, 169909, 170101, 170299, 170497,
  170689, 170887, 171079, 171271, 171469, 171659, 171851, 172049, 172243, 172441, 172633, 172829,
  173023, 173219, 173359, 173549, 173743, 173933, 174121, 174311, 174491, 174679, 174877, 175069,
  175267, 175463, 175663, 175859, 176053, 176243, 176431, 176629, 176819, 177019, 177217, 177409,
  177601, 177797, 177979, 178169, 178361, 178561, 178757, 178951, 179143, 179327, 179527, 179719,
  179917, 180097, 180289, 180473, 180667, 180847, 181039, 181219, 181409, 181609, 181789, 181981,
  182179, 182353, 182549, 182747, 182933, 183119, 183319, 183511, 183709, 183907, 184087, 184279,
  184477, 184669, 184859, 185057, 185243, 185441, 185641, 185833, 186023, 186211, 186397, 186587,
  186773, 186959, 187141, 187339, 187531, 187721, 187921, 188107, 188303, 188491, 188687, 188869,
  189067, 189257, 189439, 189619, 189817, 189997, 190181, 190369, 190543, 190717, 190913, 191099,
  191299, 191497, 191693, 191861, 192053, 192251, 192431, 192631, 192817, 193013, 193201, 193393,
  193577, 193771, 193957, 194149, 194323, 194521, 194717, 194917, 195103, 195281, 195479, 195677,
  195869, 196051, 196247, 196439, 196613, 196799, 196993, 197161, 197359, 197551, 197741, 197933,
  198127, 198323, 198503, 198701, 198901, 199081, 199267, 199457, 199657, 199853, 200041, 200237,
  200437, 200609, 200807, 201007, 201203, 201403, 201599, 201797, 201997, 202187, 202387, 202577,
  202777, 202973, 203173, 203363, 203563, 203761, 203953, 204151, 204331, 204521, 204719, 204917,
  205111, 205307, 205507, 205703, 205883, 206083, 206281, 206477, 206651, 206827, 207017, 207199,
  207377, 207569, 207769, 207967, 208147, 208337, 208529, 208729, 208927, 209123, 209317, 209497,
  209687, 209887, 210071, 210263, 210461, 210659, 210857, 211051, 211247, 211441, 211639, 211817,
  211997, 212183, 212383, 212579, 212777, 212969, 213149, 213349, 213539, 213737, 213929, 214129,
  214309, 214507, 214691, 214891, 215087, 215279, 215471, 215659, 215857, 216037, 216233, 216431,
  216617, 216803, 217003, 217201, 217397, 217579, 217771, 217969, 218149, 218287, 218479, 218677,
  218873, 219071, 219251, 219451, 219649, 219847, 220021, 220217, 220411, 220589, 220789, 220973,
  221173, 221327, 221509, 221707, 221891, 222073, 222269, 222461, 222659, 222857, 223051, 223247,
  223441, 223637, 223837, 224033, 224233, 224429, 224629, 224813, 224993, 225167, 225353, 225529,
  225721, 225919, 226103, 226283, 226483, 226669, 226843, 227027, 227219, 227419, 227611, 227797,
  227993, 228181, 228359, 228559, 228757, 228953, 229153, 229351, 229549, 229739, 229939, 230137,
  230327, 230507, 230693, 230891, 231079, 231277, 231463, 231661, 231859, 232051, 232217, 232417,
  232607, 232801, 232987, 233183, 233371, 233557, 233747, 233941, 234139, 234331, 234529, 234727,
  234917, 235117, 235309, 235493, 235679, 235877, 236077, 236261, 236461, 236659, 236813, 237011,
  237203, 237401, 237581, 237781, 237977, 238171, 238369, 238547, 238747, 238943, 239137, 239333,
  239531, 239731, 239929, 240113, 240287, 240479, 240677, 240869, 241069, 241261, 241453, 241651,
  241847, 242009, 242201, 242399, 242591, 242789, 242989, 243167, 243367, 243553, 243709, 243889,
  244087, 244261, 244457, 244639, 244837, 245033, 245209, 245407, 245593, 245789, 245989, 246187,
  246371, 246569, 246769, 246947, 247141, 247339, 247531, 247729, 247913, 248099, 248299, 248483,
  248683, 248879, 249079]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
/-- Every entry is prime and every adjacent gap is at most 200. -/
theorem ladder500_checked : primeChain 200 (2 :: ladder500Tail) = true := by
  simp only [ladder500Tail, primeChain, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

set_option maxRecDepth 65536 in
/-- The prime ladder reaches the height range for all lengths through 500. -/
theorem ladder500_last : 249001 ≤ (2 :: ladder500Tail).getLast (by simp) := by
  decide +kernel

/-- Unconditional small-step even-power exclusion for every positive starting
term and every length `4 ≤ k ≤ 500`. -/
theorem small_steps_even_to_five_hundred {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hk500 : k ≤ 500) (hl : 2 ∣ l)
    (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  by_cases hk200 : k ≤ 200
  · exact small_steps_even_to_two_hundred hn hd hd2 hcop hk hk200 hl q
  · apply no_even_power_of_primeChain (g := 200) (a := 2) (ps := ladder500Tail)
      hn hd hd2 hcop (by omega) hl (by decide) (by omega) (by omega) ?_
      ladder500_checked q
    have hpow := Nat.pow_le_pow_left (show k-1 ≤ 499 by omega) 2
    have h499 : (499 : ℕ)^2 = 249001 := by norm_num
    rw [h499] at hpow
    exact hpow.trans ladder500_last

set_option maxRecDepth 65536 in
/-- An explicit prime ladder for the height range through length 1000. -/
def ladder1000Tail : List ℕ := [
  499, 997, 1493, 1993, 2477, 2971, 3469, 3967, 4463, 4957, 5449, 5939,
  6427, 6917, 7417, 7907, 8389, 8887, 9377, 9871, 10369, 10867, 11353, 11839,
  12329, 12829, 13327, 13807, 14303, 14797, 15289, 15787, 16273, 16763, 17257, 17749,
  18233, 18731, 19231, 19727, 20219, 20719, 21211, 21701, 22193, 22691, 23189, 23689,
  24181, 24677, 25171, 25667, 26161, 26647, 27143, 27631, 28123, 28621, 29101, 29599,
  30097, 30593, 31091, 31583, 32083, 32579, 33073, 33569, 34061, 34549, 35027, 35527,
  36017, 36497, 36997, 37493, 37993, 38461, 38959, 39451, 39937, 40433, 40933, 41413,
  41911, 42409, 42901, 43399, 43891, 44389, 44887, 45377, 45869, 46351, 46831, 47317,
  47809, 48299, 48799, 49297, 49789, 50287, 50777, 51263, 51749, 52249, 52747, 53239,
  53731, 54217, 54713, 55213, 55711, 56209, 56701, 57193, 57689, 58189, 58687, 59183,
  59671, 60169, 60661, 61153, 61651, 62143, 62639, 63131, 63629, 64123, 64621, 65119,
  65617, 66109, 66601, 67079, 67579, 68071, 68567, 69067, 69557, 70051, 70549, 71039,
  71537, 72031, 72503, 72997, 73483, 73973, 74471, 74959, 75437, 75937, 76423, 76919,
  77419, 77899, 78367, 78857, 79357, 79847, 80347, 80833, 81331, 81817, 82307, 82799,
  83299, 83791, 84263, 84761, 85259, 85751, 86249, 86743, 87223, 87721, 88211, 88681,
  89153, 89653, 90149, 90647, 91141, 91639, 92119, 92593, 93089, 93581, 94079, 94573,
  95071, 95569, 96059, 96557, 97039, 97523, 98017, 98507, 98999, 99497, 99991, 100483,
  100981, 101477, 101977, 102461, 102953, 103451, 103951, 104417, 104917, 105407, 105907, 106397,
  106877, 107377, 107873, 108359, 108827, 109321, 109819, 110311, 110807, 111301, 111799, 112297,
  112787, 113287, 113783, 114281, 114781, 115279, 115777, 116273, 116747, 117241, 117731, 118219,
  118717, 119191, 119689, 120181, 120677, 121171, 121661, 122149, 122611, 123091, 123583, 124067,
  124567, 125063, 125551, 126047, 126547, 127037, 127529, 128021, 128521, 129011, 129509, 130003,
  130489, 130987, 131479, 131969, 132469, 132967, 133451, 133949, 134443, 134923, 135409, 135899,
  136399, 136897, 137393, 137873, 138373, 138869, 139369, 139861, 140351, 140839, 141319, 141811,
  142297, 142789, 143287, 143779, 144271, 144763, 145259, 145759, 146249, 146749, 147229, 147727,
  148207, 148693, 149183, 149629, 150107, 150607, 151091, 151579, 152077, 152567, 153067, 153563,
  154061, 154543, 155027, 155521, 156019, 156511, 157007, 157489, 157951, 158449, 158941, 159437,
  159937, 160423, 160907, 161407, 161881, 162359, 162859, 163351, 163847, 164341, 164839, 165331,
  165829, 166319, 166807, 167269, 167759, 168253, 168743, 169243, 169733, 170231, 170711, 171203,
  171697, 172181, 172681, 173177, 173671, 174169, 174659, 175141, 175633, 176129, 176629, 177127,
  177623, 178117, 178613, 179111, 179603, 180097, 180569, 181063, 181553, 182047, 182537, 183037,
  183527, 184013, 184511, 184999, 185491, 185987, 186481, 186959, 187441, 187931, 188431, 188927,
  189421, 189913, 190409, 190909, 191353, 191837, 192323, 192817, 193301, 193799, 194269, 194767,
  195259, 195751, 196247, 196739, 197233, 197713, 198197, 198689, 199181, 199679, 200177, 200671,
  201167, 201667, 202129, 202627, 203117, 203617, 204107, 204601, 205097, 205589, 206083, 206551,
  207041, 207541, 208037, 208529, 209029, 209519, 210019, 210499, 210967, 211457, 211949, 212447,
  212923, 213407, 213901, 214399, 214891, 215389, 215863, 216347, 216841, 217339, 217829, 218287,
  218783, 219281, 219767, 220243, 220721, 221219, 221719, 222199, 222679, 223151, 223637, 224131,
  224629, 225119, 225619, 226103, 226601, 227093, 227593, 228077, 228577, 229037, 229529, 230017,
  230507, 231001, 231493, 231967, 232459, 232937, 233437, 233923, 234383, 234869, 235369, 235849,
  236339, 236813, 237313, 237791, 238291, 238789, 239287, 239783, 240283, 240769, 241261, 241739,
  242227, 242713, 243209, 243709, 244199, 244691, 245183, 245683, 246173, 246661, 247141, 247633,
  248119, 248609, 249107, 249607, 250091, 250583, 251081, 251567, 252037, 252533, 253013, 253507,
  254003, 254491, 254987, 255487, 255977, 256471, 256967, 257459, 257953, 258449, 258949, 259429,
  259907, 260399, 260893, 261389, 261887, 262387, 262883, 263383, 263881, 264371, 264871, 265339,
  265831, 266297, 266797, 267277, 267763, 268253, 268747, 269237, 269723, 270223, 270719, 271217,
  271703, 272203, 272693, 273193, 273653, 274147, 274627, 275087, 275581, 276079, 276557, 277051,
  277549, 278041, 278503, 279001, 279481, 279977, 280463, 280963, 281431, 281927, 282427, 282917,
  283411, 283909, 284407, 284899, 285377, 285871, 286369, 286859, 287347, 287821, 288317, 288817,
  289309, 289789, 290249, 290737, 291217, 291701, 292183, 292679, 293179, 293677, 294169, 294659,
  295153, 295601, 296099, 296591, 297083, 297581, 298063, 298559, 299059, 299539, 300023, 300511,
  300997, 301493, 301993, 302483, 302983, 303473, 303959, 304459, 304949, 305449, 305947, 306437,
  306919, 307409, 307903, 308383, 308857, 309317, 309811, 310291, 310789, 311279, 311749, 312241,
  312737, 313219, 313717, 314213, 314711, 315199, 315697, 316193, 316691, 317189, 317671, 318161,
  318653, 319147, 319639, 320119, 320611, 321109, 321593, 322093, 322591, 323087, 323581, 324073,
  324557, 325051, 325543, 326023, 326503, 327001, 327499, 327983, 328481, 328981, 329473, 329969,
  330469, 330943, 331423, 331921, 332417, 332903, 333397, 333871, 334363, 334861, 335347, 335843,
  336317, 336803, 337301, 337793, 338293, 338791, 339289, 339769, 340267, 340757, 341233, 341729,
  342211, 342697, 343193, 343687, 344177, 344671, 345143, 345643, 346141, 346639, 347131, 347629,
  348097, 348587, 349081, 349579, 350039, 350521, 351011, 351503, 351991, 352489, 352973, 353473,
  353963, 354463, 354961, 355457, 355951, 356449, 356947, 357437, 357913, 358373, 358867, 359357,
  359851, 360337, 360827, 361327, 361807, 362303, 362801, 363277, 363773, 364271, 364759, 365257,
  365749, 366239, 366733, 367231, 367721, 368197, 368689, 369181, 369673, 370169, 370663, 371153,
  371639, 372137, 372637, 373127, 373621, 374117, 374603, 375103, 375593, 376081, 376577, 377071,
  377563, 378041, 378533, 379033, 379531, 379999, 380483, 380983, 381481, 381977, 382463, 382961,
  383459, 383951, 384437, 384919, 385417, 385907, 386401, 386891, 387371, 387857, 388351, 388837,
  389303, 389797, 390289, 390781, 391273, 391757, 392251, 392741, 393241, 393739, 394223, 394721,
  395201, 395701, 396199, 396679, 397153, 397643, 398143, 398627, 399107, 399601, 400093, 400579,
  401077, 401567, 402053, 402551, 403049, 403549, 404029, 404527, 405011, 405499, 405997, 406481,
  406981, 407471, 407971, 408469, 408959, 409441, 409933, 410413, 410903, 411379, 411841, 412339,
  412831, 413299, 413783, 414283, 414779, 415273, 415759, 416257, 416719, 417217, 417691, 418189,
  418667, 419161, 419651, 420149, 420613, 421103, 421559, 422057, 422557, 423053, 423547, 424037,
  424537, 425027, 425521, 426011, 426487, 426973, 427457, 427957, 428429, 428899, 429397, 429889,
  430357, 430847, 431339, 431833, 432323, 432799, 433291, 433787, 434267, 434761, 435257, 435751,
  436231, 436729, 437219, 437719, 438211, 438707, 439199, 439697, 440183, 440683, 441179, 441667,
  442157, 442633, 443129, 443629, 444127, 444623, 445103, 445597, 446087, 446569, 447067, 447541,
  448031, 448531, 449011, 449473, 449971, 450451, 450949, 451441, 451939, 452401, 452873, 453371,
  453851, 454351, 454849, 455341, 455831, 456329, 456821, 457319, 457817, 458317, 458807, 459301,
  459791, 460289, 460787, 461273, 461717, 462199, 462697, 463189, 463679, 464173, 464663, 465163,
  465659, 466153, 466651, 467147, 467641, 468137, 468623, 469121, 469613, 470089, 470579, 471073,
  471571, 472067, 472561, 473027, 473527, 474017, 474503, 474983, 475483, 475973, 476467, 476929,
  477409, 477899, 478399, 478897, 479387, 479881, 480379, 480853, 481343, 481843, 482323, 482819,
  483317, 483811, 484303, 484787, 485263, 485753, 486247, 486721, 487219, 487717, 488209, 488701,
  489197, 489691, 490183, 490663, 491159, 491653, 492113, 492601, 493093, 493583, 494083, 494567,
  495067, 495563, 496063, 496549, 497047, 497537, 498013, 498497, 498989, 499483, 499979, 500473,
  500957, 501451, 501947, 502441, 502937, 503431, 503929, 504403, 504901, 505399, 505877, 506357,
  506843, 507329, 507827, 508327, 508817, 509317, 509801, 510299, 510793, 511289, 511787, 512287,
  512779, 513277, 513769, 514249, 514747, 515237, 515737, 516233, 516727, 517217, 517717, 518209,
  518699, 519193, 519691, 520151, 520649, 521137, 521603, 522083, 522569, 523049, 523543, 523997,
  524497, 524983, 525467, 525961, 526459, 526957, 527453, 527941, 528433, 528929, 529423, 529871,
  530359, 530857, 531353, 531847, 532333, 532823, 533321, 533821, 534311, 534811, 535303, 535793,
  536293, 536791, 537287, 537787, 538283, 538777, 539269, 539761, 540251, 540751, 541249, 541727,
  542219, 542719, 543217, 543713, 544199, 544699, 545189, 545663, 546151, 546643, 547139, 547639,
  548123, 548623, 549121, 549607, 550073, 550553, 551039, 551539, 552031, 552527, 553013, 553513,
  554011, 554503, 554977, 555461, 555953, 556441, 556939, 557423, 557903, 558401, 558893, 559369,
  559859, 560353, 560837, 561313, 561809, 562307, 562789, 563287, 563777, 564271, 564761, 565261,
  565727, 566227, 566723, 567209, 567689, 568189, 568679, 569161, 569659, 570139, 570637, 571133,
  571633, 572107, 572599, 573047, 573527, 574003, 574501, 574969, 575441, 575941, 576439, 576899,
  577399, 577897, 578371, 578861, 579353, 579851, 580343, 580843, 581341, 581821, 582319, 582809,
  583301, 583801, 584281, 584777, 585271, 585757, 586237, 586723, 587219, 587711, 588199, 588683,
  589181, 589681, 590171, 590669, 591163, 591659, 592157, 592649, 593149, 593647, 594137, 594637,
  595129, 595627, 596119, 596611, 597073, 597559, 598057, 598541, 599023, 599519, 600011, 600487,
  600983, 601457, 601949, 602431, 602929, 603401, 603901, 604397, 604883, 605369, 605867, 606341,
  606839, 607339, 607837, 608303, 608789, 609289, 609781, 610279, 610763, 611263, 611753, 612229,
  612727, 613219, 613699, 614183, 614683, 615161, 615661, 616157, 616643, 617131, 617587, 618083,
  618581, 619079, 619573, 620051, 620549, 621043, 621541, 622019, 622519, 623017, 623477, 623977,
  624469, 624961, 625451, 625943, 626443, 626929, 627391, 627859, 628357, 628841, 629341, 629819,
  630319, 630803, 631291, 631789, 632273, 632773, 633271, 633767, 634267, 634759, 635251, 635737,
  636217, 636697, 637171, 637669, 638161, 638633, 639091, 639589, 640069, 640531, 640993, 641491,
  641981, 642457, 642953, 643453, 643949, 644447, 644933, 645433, 645907, 646403, 646897, 647371,
  647861, 648343, 648841, 649321, 649813, 650291, 650779, 651271, 651769, 652261, 652759, 653243,
  653743, 654233, 654727, 655223, 655723, 656221, 656707, 657197, 657661, 658159, 658649, 659137,
  659629, 660119, 660619, 661117, 661613, 662111, 662591, 663071, 663571, 664067, 664561, 665053,
  665549, 666041, 666541, 667021, 667519, 668009, 668509, 668999, 669481, 669971, 670471, 670963,
  671443, 671941, 672439, 672937, 673429, 673921, 674419, 674903, 675391, 675889, 676387, 676883,
  677371, 677857, 678343, 678833, 679333, 679829, 680327, 680809, 681293, 681787, 682277, 682777,
  683273, 683759, 684239, 684731, 685231, 685723, 686209, 686687, 687179, 687679, 688159, 688657,
  689141, 689641, 690139, 690629, 691129, 691591, 692089, 692581, 693079, 693571, 694069, 694567,
  695059, 695509, 695999, 696497, 696991, 697481, 697979, 698471, 698939, 699437, 699931, 700429,
  700919, 701419, 701903, 702391, 702887, 703379, 703873, 704357, 704857, 705317, 705787, 706283,
  706763, 707261, 707753, 708251, 708751, 709237, 709729, 710221, 710713, 711209, 711709, 712199,
  712697, 713191, 713681, 714169, 714619, 715109, 715579, 716063, 716563, 717047, 717539, 718007,
  718493, 718973, 719447, 719947, 720439, 720931, 721397, 721891, 722389, 722881, 723379, 723859,
  724331, 724813, 725303, 725801, 726301, 726797, 727297, 727781, 728281, 728771, 729271, 729761,
  730253, 730753, 731251, 731741, 732239, 732731, 733189, 733687, 734177, 734663, 735157, 735653,
  736147, 736639, 737131, 737629, 738121, 738589, 739087, 739579, 740059, 740549, 741043, 741541,
  742037, 742537, 743027, 743507, 743989, 744451, 744949, 745397, 745873, 746371, 746869, 747361,
  747853, 748343, 748831, 749323, 749809, 750287, 750787, 751277, 751763, 752263, 752747, 753229,
  753721, 754217, 754717, 755213, 755707, 756199, 756689, 757181, 757661, 758159, 758633, 759131,
  759631, 760129, 760621, 761119, 761611, 762101, 762599, 763093, 763583, 764081, 764563, 765059,
  765539, 766039, 766531, 767029, 767527, 768013, 768503, 769003, 769487, 769987, 770459, 770951,
  771439, 771937, 772403, 772903, 773393, 773879, 774377, 774863, 775363, 775861, 776357, 776851,
  777349, 777839, 778333, 778831, 779329, 779827, 780323, 780823, 781321, 781819, 782311, 782791,
  783283, 783781, 784249, 784727, 785227, 785717, 786211, 786707, 787207, 787697, 788189, 788687,
  789181, 789673, 790171, 790651, 791137, 791629, 792119, 792613, 793103, 793601, 794089, 794587,
  795083, 795581, 796067, 796567, 797063, 797561, 798059, 798533, 799031, 799529, 800029, 800521,
  801019, 801517, 802007, 802499, 802987, 803483, 803977, 804473, 804943, 805421, 805913, 806389,
  806857, 807337, 807817, 808309, 808793, 809273, 809771, 810269, 810769, 811259, 811757, 812257,
  812731, 813227, 813721, 814213, 814699, 815197, 815693, 816191, 816691, 817183, 817679, 818173,
  818659, 819157, 819653, 820133, 820627, 821113, 821603, 822079, 822571, 823051, 823547, 824039,
  824539, 825029, 825527, 826019, 826499, 826997, 827473, 827969, 828449, 828941, 829399, 829883,
  830383, 830873, 831373, 831863, 832361, 832861, 833353, 833843, 834341, 834829, 835327, 835823,
  836317, 836807, 837307, 837797, 838249, 838711, 839207, 839693, 840187, 840683, 841157, 841651,
  842147, 842627, 843127, 843613, 844111, 844609, 845099, 845599, 846067, 846563, 847051, 847549,
  848017, 848489, 848983, 849481, 849973, 850457, 850951, 851449, 851899, 852391, 852889, 853387,
  853873, 854363, 854849, 855331, 855821, 856309, 856799, 857287, 857749, 858241, 858713, 859213,
  859709, 860143, 860641, 861139, 861617, 862117, 862607, 863087, 863561, 864053, 864551, 865049,
  865537, 866029, 866519, 867011, 867511, 867991, 868489, 868957, 869443, 869927, 870413, 870911,
  871393, 871883, 872383, 872863, 873359, 873787, 874277, 874777, 875269, 875761, 876257, 876751,
  877237, 877699, 878197, 878681, 879181, 879679, 880153, 880603, 881099, 881597, 882083, 882577,
  883073, 883549, 884029, 884501, 884999, 885497, 885991, 886471, 886969, 887459, 887947, 888443,
  888931, 889429, 889921, 890419, 890893, 891391, 891889, 892387, 892877, 893363, 893863, 894343,
  894811, 895309, 895801, 896299, 896783, 897271, 897751, 898243, 898727, 899221, 899719, 900217,
  900701, 901193, 901687, 902179, 902677, 903163, 903649, 904147, 904643, 905143, 905629, 906121,
  906617, 907111, 907589, 908081, 908581, 909071, 909547, 910031, 910523, 911023, 911507, 912007,
  912497, 912991, 913487, 913981, 914477, 914971, 915451, 915949, 916441, 916939, 917407, 917893,
  918389, 918889, 919381, 919871, 920371, 920869, 921353, 921841, 922333, 922813, 923311, 923809,
  924299, 924793, 925291, 925789, 926273, 926767, 927259, 927743, 928231, 928703, 929197, 929693,
  930191, 930689, 931181, 931657, 932153, 932651, 933151, 933649, 934127, 934613, 935113, 935603,
  936097, 936587, 937067, 937537, 938033, 938533, 939019, 939511, 940003, 940501, 940993, 941491,
  941989, 942479, 942979, 943477, 943967, 944467, 944963, 945463, 945961, 946459, 946949, 947449,
  947927, 948427, 948907, 949391, 949891, 950363, 950839, 951331, 951829, 952313, 952813, 953297,
  953791, 954287, 954763, 955261, 955729, 956177, 956633, 957133, 957611, 958063, 958553, 959009,
  959489, 959969, 960467, 960961, 961459, 961957, 962447, 962921, 963419, 963913, 964373, 964871,
  965369, 965857, 966353, 966817, 967297, 967787, 968273, 968761, 969259, 969757, 970247, 970747,
  971237, 971723, 972221, 972721, 973213, 973691, 974189, 974657, 975157, 975649, 976147, 976643,
  977107, 977593, 978091, 978569, 979063, 979553, 980047, 980503, 980999, 981493, 981983, 982453,
  982939, 983431, 983929, 984427, 984923, 985417, 985903, 986369, 986857, 987353, 987851, 988343,
  988837, 989327, 989827, 990323, 990809, 991273, 991751, 992249, 992737, 993233, 993703, 994199,
  994699, 995173, 995669, 996169, 996649, 997147, 997637, 998117]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
/-- Every entry is prime and every adjacent gap is at most 500. -/
theorem ladder1000_checked : primeChain 500 (2 :: ladder1000Tail) = true := by
  simp only [ladder1000Tail, primeChain, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

set_option maxRecDepth 65536 in
/-- The ladder reaches the height range for all lengths through 1000. -/
theorem ladder1000_last : 998001 ≤ (2 :: ladder1000Tail).getLast (by simp) := by
  decide +kernel

/-- Unconditional small-step even-power exclusion for every positive starting
term and every length `4 ≤ k ≤ 1000`. -/
theorem small_steps_even_to_thousand {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hk1000 : k ≤ 1000) (hl : 2 ∣ l)
    (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  by_cases hk500 : k ≤ 500
  · exact small_steps_even_to_five_hundred hn hd hd2 hcop hk hk500 hl q
  · apply no_even_power_of_primeChain (g := 500) (a := 2) (ps := ladder1000Tail)
      hn hd hd2 hcop (by omega) hl (by decide) (by omega) (by omega) ?_
      ladder1000_checked q
    have hpow := Nat.pow_le_pow_left (show k-1 ≤ 999 by omega) 2
    have h999 : (999 : ℕ)^2 = 998001 := by norm_num
    rw [h999] at hpow
    exact hpow.trans ladder1000_last

/-- The smoothness formulation of the large-prime obstruction: if a
primitive small-step progression has an even-power product, every prime
factor of that product is strictly below its length. -/
theorem product_smooth_of_even_power {n d k l q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ∣ l)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^l) :
    (∏ j ∈ Finset.range k, (n+j*d)) ∈ Nat.smoothNumbers k := by
  apply Nat.mem_smoothNumbers.mpr
  constructor
  · have hpos : 0 < ∏ j ∈ Finset.range k, (n+j*d) := by
      apply Finset.prod_pos
      intro i hi
      omega
    exact hpos.ne'
  · intro p hp
    exact prime_dvd_product_lt_length_of_even_power hn hd hd2 hcop hk hl hprod
      (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)

/-- At every length at least four, the elementary small-initial-term regions
and the complementary global-height region are unconditionally excluded for
both steps and all even exponents. The gap between these regions is not
claimed to be covered here. -/
theorem small_steps_even_in_elementary_regions {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ∣ l)
    (hregion : (d = 1 ∧ n ≤ k) ∨ (d = 2 ∧ n ≤ 2*k-1) ∨
      ((k-1)^2*d^2 ≤ 4*n)) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  rcases hregion with ⟨hd1, hsmall⟩ | ⟨hd2eq, hsmall⟩ | hheight
  · exact small_initial_no_even_power hn hk hl (Or.inl ⟨hd1, hsmall⟩) q
  · subst d
    have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop)
    exact small_initial_no_even_power hn hk hl (Or.inr ⟨rfl, hodd, hsmall⟩) q
  · by_cases h4 : k = 4
    · subst k
      exact (ExploreAP.erdos_formula_iff 4 l).mp
        (ConcordantDescent.erdos672_four_even l hl) n hn d hd hcop q
    · exact Erdos672KernelBounds.no_even_power_above_height hn hd hcop (by omega)
        hl hheight

/-- Lengths covered without any large-prime hypothesis: all lengths up to
1000, all prime lengths, and all lengths immediately preceding a prime
congruent to three modulo four. -/
def CoveredLength (k : ℕ) : Prop :=
  k ≤ 1000 ∨ k.Prime ∨ ((k+1).Prime ∧ (k+1) % 4 = 3)

/-- The combined unconditional result. No claim is made for a composite
length beyond 1000 unless the displayed prime-successor condition holds. -/
theorem small_steps_even_covered_length {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2)
    (hcop : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ∣ l)
    (hcovered : CoveredLength k) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  rcases hcovered with hsmall | hprime | ⟨hp, hpmod⟩
  · exact small_steps_even_to_thousand hn hd hd2 hcop hk hsmall hl q
  · exact small_steps_even_prime_length hn hd hd2 hcop hk hprime hl q
  · exact small_steps_even_prime_successor_three_mod_four hn hd hd2 hcop hk hp hpmod hl q

/-- The same result, stated directly for the `Finset` and `Set.IsAPOfLengthWith`
formulation of `Submission.Spec`. The additional step and length conditions
are explicit; this is not `Erdos672With k l` for unrestricted steps. -/
theorem spec_small_steps_even_covered_length {k l : ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) (hcovered : CoveredLength k) :
    ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
      d ≤ 2 → Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q^l := by
  intro s _ n hn d hd hcop hd2 hap q
  have heq : s = ExploreAP.ap k n d := ((ExploreAP.ap_spec_iff s k n d).mp hap).2
  rw [heq, ExploreAP.ap_prod k n d hd]
  exact small_steps_even_covered_length hn hd hd2 hcop hk hl hcovered q

/-- Dirichlet supplies arbitrarily large composite lengths in the new
prime-successor family, so this part is not a finite computation. -/
theorem arbitrarily_large_composite_covered_lengths (K : ℕ) :
    ∃ k > K, 4 ≤ k ∧ ¬ k.Prime ∧ (k+1).Prime ∧ (k+1)%4 = 3 := by
  obtain ⟨p, hpgt, hp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (K+5) (q := 4) (a := 3) (by decide) (by decide)
  have hpmod' : p % 4 = 3 := by
    change p % 4 = 3 % 4 at hpmod
    norm_num at hpmod
    exact hpmod
  let k := p-1
  have hk1 : k+1 = p := by dsimp [k]; omega
  have hkgt : K < k := by dsimp [k]; omega
  have hk4 : 4 ≤ k := by dsimp [k]; omega
  have hkeven : k % 2 = 0 := by omega
  have hknotprime : ¬ k.Prime := by
    intro hkprime
    rcases hkprime.eq_two_or_odd with htwo | hodd <;> omega
  refine ⟨k, hkgt, hk4, hknotprime, ?_, ?_⟩
  · simpa only [hk1] using hp
  · simpa only [hk1] using hpmod'

/-- Explicitly, arbitrarily large composite lengths have the unconditional
small-step nonpower property for every positive starting term and every even
exponent. -/
theorem arbitrarily_large_composite_nonpower_lengths (K : ℕ) :
    ∃ k > K, 4 ≤ k ∧ ¬ k.Prime ∧
      ∀ n > 0, ∀ d > 0, d ≤ 2 → n.gcd d = 1 →
        ∀ l, 2 ∣ l → ∀ q : ℕ, (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  obtain ⟨k, hkK, hk4, hknp, hp, hpmod⟩ := arbitrarily_large_composite_covered_lengths K
  refine ⟨k, hkK, hk4, hknp, ?_⟩
  intro n hn d hd hd2 hcop l hl q
  exact small_steps_even_prime_successor_three_mod_four hn hd hd2 hcop hk4 hp hpmod hl q

/-- If `k+1` is prime, any hypothetical square product in a primitive
small-step progression forces `k+1` to divide the *next*, excluded term,
forces that prime to be `1 mod 4`, and forces the square root to be a square
root of `-1` modulo that prime. -/
theorem prime_successor_square_product_congruence {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2) (hcop : n.gcd d = 1)
    (hk : 4 ≤ k) (hp : (k+1).Prime)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    k+1 ∣ n+k*d ∧ (k+1)%4 = 1 ∧ (q : ZMod (k+1))^2 = -1 := by
  have hdk : d < k+1 := by omega
  have hcopdp : d.Coprime (k+1) :=
    ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hd hdk)).symm
  obtain ⟨i, hip, hdiv⟩ := exists_term_divisible_of_coprime_step (n := n) hp.pos hcopdp
  have hi : ¬ i < k := by
    intro hi
    exact (no_even_power_of_large_prime hn hd hd2 hcop hk (by decide : 2 ∣ 2)
      hi hp (by omega) hdiv q) hprod
  have hik : i = k := by omega
  subst i
  have hmod := residue_of_next_term_dvd hdiv
  have hcast := product_cast_eq_neg_one_of_residue hp hd hdk hmod
  have hroot : (q : ZMod (k+1))^2 = -1 := by
    calc
      (q : ZMod (k+1))^2 = ((∏ j ∈ Finset.range k, (n+j*d) : ℕ) : ZMod (k+1)) := by
        rw [hprod, Nat.cast_pow]
      _ = -1 := hcast
  let : Fact (k+1).Prime := ⟨hp⟩
  have hsquare : IsSquare (-1 : ZMod (k+1)) :=
    (isSquare_iff_exists_sq _).mpr ⟨(q : ZMod (k+1)), hroot.symm⟩
  have hpmod3 : (k+1)%4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsquare
  have hpodd : (k+1)%2 = 1 := by
    rcases hp.eq_two_or_odd with htwo | hodd
    · omega
    · exact hodd
  exact ⟨hdiv, by omega, hroot⟩

/-- For any prime successor length (of either odd residue modulo four), the
unresolved congruence class is the one where the next term is divisible by
`k+1`; every other starting term is unconditionally excluded. -/
theorem small_steps_even_prime_successor_of_next_not_divisible {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2) (hcop : n.gcd d = 1)
    (hk : 4 ≤ k) (hp : (k+1).Prime) (hl : 2 ∣ l)
    (hnot : ¬ k+1 ∣ n+k*d) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  intro hprod
  obtain ⟨r, hr⟩ := even_power_is_square (q := q) hl
  have hsq := hprod.trans hr
  exact hnot (prime_successor_square_product_congruence hn hd hd2 hcop hk hp hsq).1

/-- Finite-field obstruction: if `p-1=e*m` with `m` odd, then `-1` is not an
`e`th power modulo the odd prime `p`. -/
theorem neg_one_not_power_of_odd_quotient {p e m : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (he : 0 < e)
    (hem : e*m = p-1) (hm : Odd m) :
    ¬ ∃ z : ZMod p, z^e = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.ne_of_gt he)] at hz
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) hz.symm
  have hfermat : z^(p-1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
  have hneg : ((-1 : ZMod p)^m) = -1 := hm.neg_one_pow
  have hpow := congrArg (fun a : ZMod p => a^m) hz
  rw [← pow_mul, hem, hfermat, hneg] at hpow
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by linear_combination hpow
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  omega

/-- More generally, at a prime-successor length `k=e*m` with `m` odd,
every even exponent divisible by `e` is excluded. This includes the entire
square case when `e=2`, and fourth powers for the `e=4` family. -/
theorem small_steps_prime_successor_power_odd_quotient {n d k l e m : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2) (hcop : n.gcd d = 1)
    (hk : 4 ≤ k) (hp : (k+1).Prime) (hl : 2 ∣ l)
    (he : 0 < e) (hdivexp : e ∣ l) (hkdecomp : k = e*m) (hm : Odd m)
    (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  have hdk : d < k+1 := by omega
  have hcopdp : d.Coprime (k+1) :=
    ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hd hdk)).symm
  obtain ⟨i, hip, hdiv⟩ := exists_term_divisible_of_coprime_step (n := n) hp.pos hcopdp
  by_cases hi : i < k
  · exact no_even_power_of_large_prime hn hd hd2 hcop hk hl hi hp (by omega) hdiv q
  · have hik : i = k := by omega
    subst i
    intro hprod
    have hmod := residue_of_next_term_dvd hdiv
    have hcast := product_cast_eq_neg_one_of_residue hp hd hdk hmod
    obtain ⟨t, hlt⟩ := hdivexp
    have hroot : ((q : ZMod (k+1))^t)^e = -1 := by
      calc
        ((q : ZMod (k+1))^t)^e = (q : ZMod (k+1))^l := by
          rw [← pow_mul, hlt, Nat.mul_comm]
        _ = ((∏ j ∈ Finset.range k, (n+j*d) : ℕ) : ZMod (k+1)) := by
          rw [hprod, Nat.cast_pow]
        _ = -1 := hcast
    have hem : e*m = (k+1)-1 := by omega
    exact (neg_one_not_power_of_odd_quotient hp (by omega) he hem hm) ⟨_, hroot⟩

/-- In particular, if `k+1` is prime and `5 mod 8`, every fourth power (and
therefore every exponent divisible by four) is excluded for small steps. -/
theorem small_steps_four_dvd_prime_successor_five_mod_eight {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2) (hcop : n.gcd d = 1)
    (hk : 4 ≤ k) (hp : (k+1).Prime) (hp8 : (k+1)%8 = 5)
    (hl : 4 ∣ l) (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  have hl2 : 2 ∣ l := dvd_trans (by decide : 2 ∣ 4) hl
  have hkdecomp : k = 4*(k/4) := by omega
  have hm : Odd (k/4) := Nat.odd_iff.mpr (by omega)
  exact small_steps_prime_successor_power_odd_quotient hn hd hd2 hcop hk hp hl2
    (by decide) hl hkdecomp hm q

/-- A combined explicit scope for even exponents, also including the
prime-successor odd-quotient family whose coverage depends on the exponent. -/
def CoveredEvenCase (k l : ℕ) : Prop :=
  CoveredLength k ∨
    (∃ e m, 0 < e ∧ e ∣ l ∧ k = e*m ∧ Odd m ∧ (k+1).Prime)

/-- Combined range-product result; the extra covered cases have an explicit
prime-successor and exponent-divisibility witness. -/
theorem small_steps_even_covered_case {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 2) (hcop : n.gcd d = 1)
    (hk : 4 ≤ k) (hl : 2 ∣ l) (hcase : CoveredEvenCase k l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  rcases hcase with hlength | ⟨e, m, he, hel, hkm, hm, hp⟩
  · exact small_steps_even_covered_length hn hd hd2 hcop hk hl hlength q
  · exact small_steps_prime_successor_power_odd_quotient hn hd hd2 hcop hk hp hl
      he hel hkm hm q

/-- Direct `Submission.Spec` finset/set formulation of the combined result.
The displayed condition is essential and is not asserted for all lengths. -/
theorem spec_small_steps_even_covered_case {k l : ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) (hcase : CoveredEvenCase k l) :
    ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
      d ≤ 2 → Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q^l := by
  intro s _ n hn d hd hcop hd2 hap q
  have heq : s = ExploreAP.ap k n d := ((ExploreAP.ap_spec_iff s k n d).mp hap).2
  rw [heq, ExploreAP.ap_prod k n d hd]
  exact small_steps_even_covered_case hn hd hd2 hcop hk hl hcase q

/-- Dirichlet supplies arbitrarily large composite lengths beyond the
all-even-power `CoveredLength` family for which every fourth power, and every
power with exponent divisible by four, is excluded. -/
theorem arbitrarily_large_new_fourth_power_lengths (K : ℕ) :
    ∃ k > K, 4 ≤ k ∧ ¬ CoveredLength k ∧
      ∀ n > 0, ∀ d > 0, d ≤ 2 → n.gcd d = 1 →
        ∀ l, 4 ∣ l → ∀ q : ℕ, (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  obtain ⟨p, hpgt, hp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (K+1005) (q := 8) (a := 5) (by decide) (by decide)
  have hpmod' : p % 8 = 5 := by
    change p % 8 = 5 % 8 at hpmod
    norm_num at hpmod
    exact hpmod
  let k := p-1
  have hk1 : k+1 = p := by dsimp [k]; omega
  have hkgt : K < k := by dsimp [k]; omega
  have hk4 : 4 ≤ k := by dsimp [k]; omega
  have hk1000 : 1000 < k := by dsimp [k]; omega
  have hkmod : k % 2 = 0 := by omega
  have hknotprime : ¬ k.Prime := by
    intro h
    rcases h.eq_two_or_odd with ht | ho <;> omega
  have hnotcovered : ¬ CoveredLength k := by
    intro hc
    rcases hc with hsmall | hprime | ⟨_, hmod4⟩
    · omega
    · exact hknotprime hprime
    · omega
  have hprime : (k+1).Prime := by simpa only [hk1] using hp
  have hmod8 : (k+1)%8 = 5 := by simpa only [hk1] using hpmod'
  refine ⟨k, hkgt, hk4, hnotcovered, ?_⟩
  intro n hn d hd hd2 hcop l hl q
  exact small_steps_four_dvd_prime_successor_five_mod_eight hn hd hd2 hcop hk4 hprime hmod8 hl q

/-- A concrete scope check: the uniform length/exponent certificates above
leave length `1024` uncovered. Other individual starting values may still be
covered by the elementary-region or large-prime lemmas. -/
theorem length_1024_not_in_uniform_scope (l : ℕ) : ¬ CoveredEvenCase 1024 l := by
  intro h
  rcases h with hlength | ⟨e, m, he, hel, hkm, hm, hp⟩
  · rcases hlength with hsmall | hp | ⟨hp, hmod⟩
    · omega
    · norm_num at hp
    · norm_num at hp
  · norm_num at hp

#print axioms prime_dvd_product_lt_length_of_even_power
#print axioms small_steps_even_prime_length
#print axioms small_steps_even_prime_successor_three_mod_four
#print axioms small_steps_even_to_thousand
#print axioms spec_small_steps_even_covered_length
#print axioms arbitrarily_large_composite_nonpower_lengths
#print axioms prime_successor_square_product_congruence
#print axioms small_steps_prime_successor_power_odd_quotient
#print axioms small_steps_four_dvd_prime_successor_five_mod_eight
#print axioms spec_small_steps_even_covered_case
#print axioms arbitrarily_large_new_fourth_power_lengths

end Erdos672SmallSteps
