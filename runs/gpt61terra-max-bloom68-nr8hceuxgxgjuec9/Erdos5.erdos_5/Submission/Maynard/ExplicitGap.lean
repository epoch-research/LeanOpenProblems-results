import Submission.Maynard.PrimeTupleBound
import Mathlib.NumberTheory.Chebyshev

/-!
# A numeral-only bounded prime gap

Chebyshev's explicit lower bound for the prime-counting function bounds the
20,000th prime without an extensive primality computation.  Combined with
our admissible prime tuple, it gives a practical, though nonoptimal,
numerical bound for infinitely many consecutive prime gaps.
-/

open Filter Finset
open scoped Topology

set_option maxRecDepth 32768

namespace Maynard.ExplicitGap

open Maynard.PrimeTupleBound

/-- A crude explicit upper bound for the prime with zero-based index 19999. -/
theorem prime_19999_le : Nat.nth Nat.Prime 19999 ≤ 370001 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpos : 0 < Real.log (370001 : ℝ) := Real.log_pos (by norm_num)
  have hlogbound : 2 * Real.log (370002 : ℝ) ≤ 37 * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < (370002 : ℝ) ^ 2 by positivity)
      (show (370002 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 37 by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogmono : Real.log (370001 : ℝ) ≤ Real.log (370002 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hnum : (19999 : ℝ) * Real.log (370001 : ℝ) <
      (370001 : ℝ) * Real.log 2 - Real.log (370002 : ℝ) := by
    nlinarith
  have hcheb := Chebyshev.pi_ge 370001
  norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hcheb
  have hcountR : (19999 : ℝ) < (Nat.primeCounting 370001 : ℝ) :=
    ((lt_div_iff₀ hlogpos).2 hnum).trans_le hcheb
  have hcount : 19999 < Nat.count Nat.Prime 370002 := by
    have hn : 19999 < Nat.primeCounting 370001 := by exact_mod_cast hcountR
    exact hn
  have hp := Nat.nth_lt_of_lt_count hcount
  omega

/-- A first explicit numerical consequence; the constant is not optimized. -/
theorem cofinal_bounded_prime_gaps_359999 :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ 359999 := by
  have hlo : 10002 ≤ Nat.nth Nat.Prime 10000 := by
    simpa using Nat.add_two_le_nth_prime 10000
  have hdiam : primeTupleDiameter ≤ 359999 := by
    dsimp [primeTupleDiameter]
    have hhi := prime_19999_le
    omega
  intro N
  obtain ⟨m, hm, hgap⟩ := cofinal_bounded_prime_gaps_by_prime_tuple N
  exact ⟨m, hm, hgap.trans hdiam⟩

/-- Chebyshev's explicit upper bound on `π(x)` gives a lower bound for the
prime with zero-based index 10000.  No computation of the prime list is used. -/
theorem prime_10000_ge : 36751 ≤ Nat.nth Nat.Prime 10000 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloglower : 15 * Real.log 2 ≤ Real.log (36749 : ℝ) := by
    have h := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ 15 by positivity)
      (show (2 : ℝ) ^ 15 ≤ (36749 : ℝ) by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogsqrt : Real.log (Real.sqrt (36749 : ℝ)) = Real.log (36749 : ℝ) / 2 :=
    Real.log_sqrt (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
    exact h
  have hsqrt : Real.sqrt (36749 : ℝ) ≤ 200 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hlogpos : 0 < Real.log (Real.sqrt (36749 : ℝ)) := by linarith
  have hquot : Real.log 4 * (36749 : ℝ) / Real.log (Real.sqrt (36749 : ℝ)) ≤
      (4 / 15 : ℝ) * 36749 := by
    apply (div_le_iff₀ hlogpos).2
    rw [hlog4]
    nlinarith
  have hcheb := Chebyshev.pi_le_log4_mul_div
    (x := ((36749 : ℕ) : ℝ)) (by norm_num)
  rw [Nat.floor_natCast] at hcheb
  have hcountR : (Nat.primeCounting 36749 : ℝ) < 10000 := by linarith
  have hcount : Nat.primeCounting 36749 < 10000 := by exact_mod_cast hcountR
  by_contra hn
  have hp_le : Nat.nth Nat.Prime 10000 ≤ 36750 := by omega
  have hmono := Nat.monotone_primeCounting' hp_le
  change Nat.primeCounting' (Nat.nth Nat.Prime 10000) ≤ Nat.primeCounting 36749 at hmono
  rw [Nat.primeCounting'_nth_eq] at hmono
  omega

/-- An entirely numerical unconditional bound on arbitrarily late
consecutive prime gaps. -/
theorem cofinal_bounded_prime_gaps_333250 :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ 333250 := by
  have hdiam : primeTupleDiameter ≤ 333250 := by
    dsimp [primeTupleDiameter]
    have hhi := prime_19999_le
    have hlo := prime_10000_ge
    omega
  intro N
  obtain ⟨m, hm, hgap⟩ := cofinal_bounded_prime_gaps_by_prime_tuple N
  exact ⟨m, hm, hgap.trans hdiam⟩

/-- Every gap between consecutive primes is positive. -/
theorem primeGap_pos (n : ℕ) : 0 < primeGap n := by
  change 0 < Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n
  exact Nat.sub_pos_of_lt
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega))

/-- After the exceptional gap `3 - 2`, every consecutive prime gap is even. -/
theorem primeGap_even {n : ℕ} (hn : 1 ≤ n) : Even (primeGap n) := by
  have htwo : 2 < Nat.nth Nat.Prime n := by
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show 0 < n by omega)
    simpa only [Nat.nth_prime_zero_eq_two] using h
  have htwo' : 2 < Nat.nth Nat.Prime (n + 1) := by
    have h : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
    exact htwo.trans h
  have hp : Odd (Nat.nth Nat.Prime n) :=
    (Nat.prime_nth_prime n).odd_of_ne_two (by omega)
  have hq : Odd (Nat.nth Nat.Prime (n + 1)) :=
    (Nat.prime_nth_prime (n + 1)).odd_of_ne_two (by omega)
  change Even (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n)
  exact Nat.Odd.sub_odd hq hp

/-- Any cofinal bound on prime gaps yields a positive even gap, bounded by
it, that is realized infinitely often. -/
theorem exists_repeated_even_gap_of_cofinal_bound (B : ℕ)
    (hbound : ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ B) :
    ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ Even d ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d := by
  have hfreq : ∃ᶠ m : ℕ in atTop,
      ∃ d ∈ Finset.Icc 1 B, primeGap m = d := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨m, hm, hgap⟩ := hbound N
    refine ⟨m, hm, primeGap m, ?_, rfl⟩
    exact Finset.mem_Icc.mpr ⟨primeGap_pos m, hgap⟩
  obtain ⟨d, hd, hfreqd⟩ := (Filter.frequently_exists_finset
    (Finset.Icc 1 B)).1 hfreq
  obtain ⟨m, hm, heq⟩ := (Filter.frequently_atTop.mp hfreqd) 1
  have heven : Even d := by rw [← heq]; exact primeGap_even hm
  obtain ⟨n, hn, hngap⟩ := Filter.extraction_of_frequently_atTop hfreqd
  exact ⟨d, (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2, heven, n, hn, hngap⟩

/-- Some positive even integer at most `333250` is realized as a gap between
consecutive primes infinitely often.  The integer is not identified. -/
theorem exists_repeated_even_gap :
    ∃ d : ℕ, 0 < d ∧ d ≤ 333250 ∧ Even d ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d :=
  exists_repeated_even_gap_of_cofinal_bound 333250 cofinal_bounded_prime_gaps_333250

#print axioms prime_19999_le
#print axioms prime_10000_ge
#print axioms cofinal_bounded_prime_gaps_359999
#print axioms cofinal_bounded_prime_gaps_333250
#print axioms exists_repeated_even_gap

end Maynard.ExplicitGap
