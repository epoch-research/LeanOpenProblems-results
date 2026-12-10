import Mathlib

/-!
# Quantitatively bounded prime antichains

For all sufficiently large `k`, there are exactly `k` primes between `3` and
`(2 * k)^2` such that no member divides one less than another member.

Primes in `(A, 2 * A]`, with `A ≥ 2`, form such an antichain: a positive
multiple `q - 1` of `p` in this range must equal `p`, contradicting parity.
Chebyshev's bounds and `log x = o(x)` imply that at least one of the intervals
`(k^2, 2 * k^2]` and `(2 * k^2, 4 * k^2]` contains at least `k` primes.
No explicit value of the eventual threshold is needed.
-/

set_option autoImplicit false

namespace Erdos821QuantitativeAntichain

open Filter
open scoped BigOperators

/-- The primes in the half-open interval `(a, b]`. -/
def primesBetween (a b : ℕ) : Finset ℕ :=
  Nat.primesLE b \ Nat.primesLE a

@[simp]
theorem mem_primesBetween {a b p : ℕ} :
    p ∈ primesBetween a b ↔ Nat.Prime p ∧ a < p ∧ p ≤ b := by
  simp only [primesBetween, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpb, hp⟩, hnot⟩
    refine ⟨hp, ?_, hpb⟩
    by_contra hpa
    exact hnot ⟨by omega, hp⟩
  · rintro ⟨hp, hpa, hpb⟩
    exact ⟨⟨hpb, hp⟩, fun h => (not_le.mpr hpa) h.1⟩

/-- Odd primes in a single dyadic interval cannot divide one less than one another.
The two primes need not be distinct. -/
theorem not_dvd_sub_one_of_prime_bounds {A p q : ℕ} (hA : 2 ≤ A)
    (hp : Nat.Prime p) (hpA : A < p)
    (hq : Nat.Prime q) (hqA : A < q) (hqB : q ≤ 2 * A) :
    ¬ p ∣ q - 1 := by
  intro hdvd
  have heq : q - 1 = p :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd (by omega)
  have hpodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hqodd : q % 2 = 1 := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  omega

/-- Bound a difference of Chebyshev theta values by the number of primes in
that interval times the logarithm of a common upper bound. -/
theorem theta_sub_le_card_mul_log {a b B : ℕ} (hab : a ≤ b) (hbB : b ≤ B) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) ≤
      ((primesBetween a b).card : ℝ) * Real.log (B : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← Finset.sum_sdiff_eq_sub (Nat.primesLE_mono hab)]
  calc
    ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, Real.log (p : ℝ) ≤
        ∑ _p ∈ primesBetween a b, Real.log (B : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hmem := mem_primesBetween.mp hp
      exact Real.log_le_log (by exact_mod_cast hmem.1.pos)
        (by exact_mod_cast hmem.2.2.trans hbB)
    _ = _ := by simp

/-- An elementary real inequality isolating the error terms in Chebyshev's
lower bound. The small-log hypothesis holds eventually. -/
private theorem real_gap_of_log_small (x : ℝ) (hx : 2 ≤ x)
    (hlog : Real.log x ≤ (Real.log 2 / 32) * x) :
    2 * x * Real.log (4 * x ^ 2) <
      4 * x ^ 2 * Real.log 2 - Real.log (4 * x ^ 2 + 1) -
        2 * Real.sqrt (4 * x ^ 2) * Real.log (4 * x ^ 2) -
          Real.log 4 * x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 2 using 1 <;> norm_num
  have hlog2x : Real.log 2 ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hL : Real.log (4 * x ^ 2) = 2 * Real.log 2 + 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hlog4]
    norm_num
  have hL0 : 0 ≤ Real.log (4 * x ^ 2) := Real.log_nonneg (by nlinarith)
  have hLbound : Real.log (4 * x ^ 2) ≤ (Real.log 2 / 8) * x := by
    nlinarith only [hL, hlog2x, hlog]
  have hplus : Real.log (4 * x ^ 2 + 1) ≤ 2 * Real.log (4 * x ^ 2) := by
    calc
      Real.log (4 * x ^ 2 + 1) ≤ Real.log ((4 * x ^ 2) ^ 2) := by
        apply Real.log_le_log (by positivity)
        nlinarith [sq_nonneg (4 * x ^ 2 - 1)]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hsqrt : Real.sqrt (4 * x ^ 2) = 2 * x := by
    rw [show 4 * x ^ 2 = (2 * x) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hcoef : (6 * x + 2) * Real.log (4 * x ^ 2) ≤
      8 * x * Real.log (4 * x ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hL0
  have hmass : 8 * x * Real.log (4 * x ^ 2) ≤ Real.log 2 * x ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hLbound (by positivity : 0 ≤ 8 * x)]
  have hpos : 0 < Real.log 2 * x ^ 2 := mul_pos hc (sq_pos_of_pos hx0)
  rw [hsqrt, hlog4]
  nlinarith only [hplus, hcoef, hmass, hpos]

/-- The theta mass between `k^2` and `4 * k^2` eventually exceeds the
contribution of `2 * k` primes even if each had the largest possible logarithm. -/
theorem eventually_theta_gap :
    ∀ᶠ k : ℕ in atTop,
      2 * (k : ℝ) * Real.log ((4 * k ^ 2 : ℕ) : ℝ) <
        Chebyshev.theta ((4 * k ^ 2 : ℕ) : ℝ) -
          Chebyshev.theta ((k ^ 2 : ℕ) : ℝ) := by
  have hlog : ∀ᶠ k : ℕ in atTop,
      Real.log (k : ℝ) ≤ (Real.log 2 / 32) * (k : ℝ) := by
    have hc : 0 < Real.log 2 / 32 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Real.isLittleO_log_id_atTop.bound hc)
    filter_upwards [h] with k hk
    simpa only [Real.norm_eq_abs, id_eq,
      abs_of_nonneg (Real.log_natCast_nonneg k),
      abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k)] using hk
  filter_upwards [hlog, eventually_ge_atTop 2] with k hk hk2
  have hgap := real_gap_of_log_small (k : ℝ) (by exact_mod_cast hk2) hk
  have hlo := Chebyshev.theta_ge (4 * k ^ 2)
  have hup := Chebyshev.theta_le_log4_mul_x (x := (k : ℝ) ^ 2) (sq_nonneg _)
  norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlo ⊢
  linarith

/-- Eventually, one of two adjacent dyadic intervals below `4 * k^2`
contains at least `k` primes. -/
theorem eventually_interval_card :
    ∀ᶠ k : ℕ in atTop,
      k ≤ (primesBetween (k ^ 2) (2 * k ^ 2)).card ∨
        k ≤ (primesBetween (2 * k ^ 2) (4 * k ^ 2)).card := by
  filter_upwards [eventually_theta_gap] with k hk
  by_contra! hsmall
  have hlog0 := Real.log_natCast_nonneg (4 * k ^ 2)
  have hfirst := theta_sub_le_card_mul_log
    (a := k ^ 2) (b := 2 * k ^ 2) (B := 4 * k ^ 2) (by omega) (by omega)
  have hsecond := theta_sub_le_card_mul_log
    (a := 2 * k ^ 2) (b := 4 * k ^ 2) (B := 4 * k ^ 2) (by omega) le_rfl
  have hcard1 : ((primesBetween (k ^ 2) (2 * k ^ 2)).card : ℝ) ≤ (k : ℝ) :=
    by exact_mod_cast hsmall.1.le
  have hcard2 : ((primesBetween (2 * k ^ 2) (4 * k ^ 2)).card : ℝ) ≤ (k : ℝ) :=
    by exact_mod_cast hsmall.2.le
  have hfirst' := hfirst.trans (mul_le_mul_of_nonneg_right hcard1 hlog0)
  have hsecond' := hsecond.trans (mul_le_mul_of_nonneg_right hcard2 hlog0)
  linarith

private theorem extract_antichain (a b B k : ℕ) (ha : 2 ≤ a)
    (hb : b ≤ 2 * a) (hB : b ≤ B) (hcard : k ≤ (primesBetween a b).card) :
    ∃ P : Finset ℕ, P.card = k ∧
      (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ B) ∧
      (∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) := by
  obtain ⟨P, hP, hPk⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨P, hPk, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpprime, hpa, hpb⟩ := mem_primesBetween.mp (hP hp)
    exact ⟨hpprime, by omega, hpb.trans hB⟩
  · intro p hp q hq
    obtain ⟨hpprime, hpa, _⟩ := mem_primesBetween.mp (hP hp)
    obtain ⟨hqprime, hqa, hqb⟩ := mem_primesBetween.mp (hP hq)
    exact not_dvd_sub_one_of_prime_bounds ha hpprime hpa hqprime hqa (hqb.trans hb)

/-- For every sufficiently large cardinality `k`, there is a prime antichain
of exactly that cardinality, all of whose members lie in `[3, (2 * k)^2]`.
The nondivisibility assertion includes the case `p = q`. -/
theorem exists_card_quadratic_bound :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ P : Finset ℕ, P.card = k ∧
        (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ (2 * k) ^ 2) ∧
        (∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℕ)).and eventually_interval_card)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hk2, hcard⟩ := hK k hk
  rcases hcard with hcard | hcard
  · exact extract_antichain (k ^ 2) (2 * k ^ 2) ((2 * k) ^ 2) k
      (by nlinarith) le_rfl (by nlinarith) hcard
  · exact extract_antichain (2 * k ^ 2) (4 * k ^ 2) ((2 * k) ^ 2) k
      (by nlinarith) (by omega) (by nlinarith) hcard

end Erdos821QuantitativeAntichain
