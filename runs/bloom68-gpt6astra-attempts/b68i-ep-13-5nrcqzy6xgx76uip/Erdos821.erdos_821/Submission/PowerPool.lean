import Submission.Criterion

/-!
# A quantitative lower bound from a smooth-prime pool
-/

namespace Erdos821PowerPool

open Erdos821Finite Erdos821Smooth Erdos821Criterion
open scoped BigOperators

/-! ## Elementary binomial lower bounds -/

/-- Choose one element from each of `k` disjoint blocks of size `m`.
The proof takes a single term of Vandermonde's identity at each step. -/
theorem pow_le_choose_mul (m k : ℕ) : m ^ k ≤ (m * k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    calc
      m ^ k * m ≤ (m * k).choose k * m := Nat.mul_le_mul_right m ih
      _ ≤ (m * k + m).choose (k + 1) := by
        rw [Nat.add_choose_eq]
        have h := Finset.single_le_sum
          (s := Finset.HasAntidiagonal.antidiagonal (k + 1))
          (f := fun ij : ℕ × ℕ => (m * k).choose ij.1 * m.choose ij.2)
          (fun _ _ => Nat.zero_le _)
          (show (k, 1) ∈ Finset.HasAntidiagonal.antidiagonal (k + 1) from by simp)
        simpa only [Nat.choose_one_right] using h

/-- A division-free binomial lower bound, valid also when `k = 0`. -/
theorem pow_le_choose_of_mul_le (m k N : ℕ) (h : m * k ≤ N) :
    m ^ k ≤ N.choose k :=
  (pow_le_choose_mul m k).trans (Nat.choose_le_choose k h)

/-- In particular, the natural-number (rounded-down) quotient gives a lower bound. -/
theorem div_pow_le_choose (N k : ℕ) : (N / k) ^ k ≤ N.choose k :=
  pow_le_choose_of_mul_le (N / k) k N (Nat.div_mul_le_self N k)

/-- The numerator bound for a pool of at least `B^(r-1)` elements and `k = B^2`. -/
theorem power_pool_choose_lower (r B N : ℕ) (hr : 3 ≤ r)
    (hN : B ^ (r - 1) ≤ N) :
    B ^ ((r - 3) * (B ^ 2)) ≤ N.choose (B ^ 2) := by
  rw [pow_mul]
  apply pow_le_choose_of_mul_le
  calc
    B ^ (r - 3) * B ^ 2 = B ^ ((r - 3) + 2) := (pow_add B (r - 3) 2).symm
    _ = B ^ (r - 1) := by congr 1; omega
    _ ≤ N := hN

/-! ## An elementary bound for the smooth-value denominator -/

/-- No logarithm-of-a-product estimate is needed: use `B ≤ 2^B`, raise to `r`,
and apply monotonicity of the floor logarithm. -/
theorem log_two_pow_le_mul (B r : ℕ) : Nat.log 2 (B ^ r) ≤ r * B := by
  calc
    Nat.log 2 (B ^ r) ≤ Nat.log 2 ((2 ^ B) ^ r) :=
      Nat.log_mono_right (Nat.pow_le_pow_left Nat.lt_two_pow_self.le r)
    _ = r * B := by rw [← pow_mul, Nat.log_pow (by decide : 1 < 2), Nat.mul_comm]

/-- The number of primes at most `B` is at most `B`; no prime-distribution
estimate is used. -/
theorem primeCounting_le (B : ℕ) : Nat.primeCounting B ≤ B := by
  calc
    Nat.primeCounting B = (Nat.primesLE B).card :=
      (Nat.primesLE_card_eq_primeCounting B).symm
    _ ≤ (Finset.Ioc 0 B).card := by
      rw [Nat.primesLE_eq_filter_Ioc_zero]
      exact Finset.card_filter_le _ _
    _ = B := by simp

/-- With `k = B^2`, the explicit smooth-value denominator is at most `B^k`.
Indeed its base is at most `B^4`, its exponent at most `B`, and `4*B ≤ B^2`. -/
theorem smooth_denominator_le (r B : ℕ) (hB : 4 ≤ B) (hrB : r + 1 ≤ B) :
    (B ^ 2 * Nat.log 2 (B ^ r) + 1) ^ Nat.primeCounting B ≤ B ^ (B ^ 2) := by
  have hBpos : 0 < B := by omega
  have hbase : B ^ 2 * Nat.log 2 (B ^ r) + 1 ≤ B ^ 4 := by
    calc
      B ^ 2 * Nat.log 2 (B ^ r) + 1 ≤ B ^ 2 * (r * B) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (log_two_pow_le_mul B r)) 1
      _ ≤ B ^ 2 * (r * B) + B ^ 3 :=
        Nat.add_le_add_left (Nat.one_le_pow 3 B hBpos) _
      _ = (r + 1) * B ^ 3 := by ring
      _ ≤ B * B ^ 3 := Nat.mul_le_mul_right _ hrB
      _ = B ^ 4 := by ring
  calc
    (B ^ 2 * Nat.log 2 (B ^ r) + 1) ^ Nat.primeCounting B
        ≤ (B ^ 4) ^ Nat.primeCounting B := Nat.pow_le_pow_left hbase _
    _ = B ^ (4 * Nat.primeCounting B) := (pow_mul B 4 _).symm
    _ ≤ B ^ (4 * B) :=
      Nat.pow_le_pow_right hBpos (Nat.mul_le_mul_left 4 (primeCounting_le B))
    _ ≤ B ^ (B ^ 2) := Nat.pow_le_pow_right hBpos (by nlinarith)

/-! ## Conditional power-pool theorem, with absolute exponent loss 4 -/

/-- Strong form: the witness is one of the totients of products of `B^2`
distinct primes from the given pool. For primes, the condition `3 ≤ p` says
exactly that they are odd. Every hypothesis concerns only the explicit pool. -/
theorem exists_large_inverse_totient_of_power_pool_mem
    (P : Finset ℕ) (r B : ℕ) (hr : 5 ≤ r) (hB : max 4 (r + 1) ≤ B)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ B ^ r)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ≤ B)
    (hcard : B ^ (r - 1) ≤ P.card) :
    ∃ n ∈ totientValues P (B ^ 2),
      2 ^ (B ^ 2) ≤ n ∧ n ≤ B ^ (r * (B ^ 2)) ∧
        B ^ ((r - 4) * (B ^ 2)) ≤ gLocal n := by
  have hB4 : 4 ≤ B := (le_max_left _ _).trans hB
  have hrB : r + 1 ≤ B := (le_max_right _ _).trans hB
  have hBpos : 0 < B := by omega
  have hk : B ^ 2 ≤ P.card :=
    (Nat.pow_le_pow_right hBpos (show 2 ≤ r - 1 by omega)).trans hcard
  obtain ⟨n, hn, _hpos, hupper, hcount⟩ :=
    exists_large_inverse_totient_of_prime_dvd_le P (B ^ 2) (B ^ r) B
      (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.2) hk hsmooth
  refine ⟨n, hn, two_pow_le_of_mem_totientValues P (B ^ 2)
    (fun p hp => (hP p hp).2.1) hn, ?_, ?_⟩
  · simpa only [← pow_mul] using hupper
  · have hlarge : B ^ ((r - 3) * (B ^ 2)) ≤ B ^ (B ^ 2) * gLocal n :=
      (power_pool_choose_lower r B P.card (by omega) hcard).trans
        (hcount.trans (Nat.mul_le_mul_right _ (smooth_denominator_le r B hB4 hrB)))
    have he : (r - 3) * (B ^ 2) = B ^ 2 + (r - 4) * (B ^ 2) := by
      have hr3 : r - 3 = 1 + (r - 4) := by omega
      rw [hr3]
      ring
    rw [he, pow_add] at hlarge
    exact Nat.le_of_mul_le_mul_left hlarge (pow_pos hBpos _)

/-- Explicit quantitative reduction from a finite pool of smooth-predecessor odd
primes. This is conditional on the pool, not a proof of its existence or of the
full asymptotic conjecture. The exponent loss is the fixed absolute constant 4. -/
theorem exists_large_inverse_totient_of_power_pool
    (P : Finset ℕ) (r B : ℕ) (hr : 5 ≤ r) (hB : max 4 (r + 1) ≤ B)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ B ^ r)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ≤ B)
    (hcard : B ^ (r - 1) ≤ P.card) :
    ∃ n : ℕ, 2 ^ (B ^ 2) ≤ n ∧ n ≤ B ^ (r * (B ^ 2)) ∧
      B ^ ((r - 4) * (B ^ 2)) ≤ gLocal n := by
  obtain ⟨n, _hn, hbounds⟩ :=
    exists_large_inverse_totient_of_power_pool_mem P r B hr hB hP hsmooth hcard
  exact ⟨n, hbounds⟩

/-! ## Axiom audit -/


end Erdos821PowerPool
