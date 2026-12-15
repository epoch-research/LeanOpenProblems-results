import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# A polynomial bound for ordinary primes

A quantitative elementary-prime-counting lemma for possible use in further
work on Erdős 322. This is not a power lower bound for its representation
count. The only number-theoretic input is Chebyshev's lower bound on the
prime-counting function, together with `log x = o(x)`.
-/

open Filter Asymptotics
open scoped Nat.Prime

namespace PrimeQuant322

/-- The logarithm of `k + 1` is eventually at most `k * log 2 / 8`. -/
theorem eventually_log_succ_bound :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 2 ≤ k ∧
      Real.log ((k : ℝ) + 1) ≤ (Real.log 2 / 8) * (k : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x‖ ≤ (Real.log 2 / 16) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  have hsmall_nat : ∀ᶠ k : ℕ in atTop,
      ‖Real.log (k : ℝ)‖ ≤ (Real.log 2 / 16) * ‖(k : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).eventually hsmall
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall_nat
  refine ⟨max N 2, ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := (le_max_right N 2).trans hk
  have hkN : N ≤ k + 1 := (le_max_left N 2).trans (hk.trans (Nat.le_succ k))
  have h := hN (k + 1) hkN
  have hnorm : |Real.log ((k : ℝ) + 1)| ≤
      (Real.log 2 / 16) * ((k : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)] using h
  have hlog : Real.log ((k : ℝ) + 1) ≤
      (Real.log 2 / 16) * ((k : ℝ) + 1) :=
    (le_abs_self _).trans hnorm
  have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have htwice : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
  have hscale := mul_le_mul_of_nonneg_left htwice (show 0 ≤ Real.log 2 / 16 by positivity)
  refine ⟨hk2, ?_⟩
  nlinarith

/-- For all sufficiently large `k`, there are at least `k` primes at most `k²`. -/
theorem eventually_primeCounting_square_ge :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → k ≤ Nat.primeCounting (k ^ 2) := by
  obtain ⟨N, hN⟩ := eventually_log_succ_bound
  refine ⟨N, ?_⟩
  intro k hk
  obtain ⟨hk2, hlog⟩ := hN k hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog_succ_sq : Real.log ((k : ℝ) ^ 2 + 1) ≤
      2 * Real.log ((k : ℝ) + 1) := by
    calc
      Real.log ((k : ℝ) ^ 2 + 1) ≤ Real.log (((k : ℝ) + 1) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log ((k : ℝ) + 1) := by rw [Real.log_pow]; norm_num
  have hlog_sq : Real.log ((k : ℝ) ^ 2) ≤
      2 * Real.log ((k : ℝ) + 1) := by
    calc
      Real.log ((k : ℝ) ^ 2) ≤ Real.log (((k : ℝ) + 1) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log ((k : ℝ) + 1) := by rw [Real.log_pow]; norm_num
  have hlog_sq_pos : 0 < Real.log ((k : ℝ) ^ 2) :=
    Real.log_pos (by nlinarith)
  have hlog_succ_bound : Real.log ((k : ℝ) ^ 2 + 1) ≤
      (Real.log 2 / 4) * (k : ℝ) := by linarith
  have hlog_sq_bound : Real.log ((k : ℝ) ^ 2) ≤
      (Real.log 2 / 4) * (k : ℝ) := by linarith
  have hcheb : (k : ℝ) ^ 2 * Real.log 2 - Real.log ((k : ℝ) ^ 2 + 1) ≤
      (Nat.primeCounting (k ^ 2) : ℝ) * Real.log ((k : ℝ) ^ 2) := by
    have h := Chebyshev.pi_ge (k ^ 2)
    simp only [Nat.cast_pow] at h
    exact (div_le_iff₀ hlog_sq_pos).mp h
  by_contra hbad
  have hpi_lt : (Nat.primeCounting (k ^ 2) : ℝ) < (k : ℝ) := by
    exact_mod_cast (Nat.lt_of_not_ge hbad)
  have hmul : (Nat.primeCounting (k ^ 2) : ℝ) * Real.log ((k : ℝ) ^ 2) ≤
      (k : ℝ) * ((Real.log 2 / 4) * (k : ℝ)) :=
    mul_le_mul hpi_lt.le hlog_sq_bound hlog_sq_pos.le (by positivity)
  have hkle : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hlog_succ_bound' : Real.log ((k : ℝ) ^ 2 + 1) ≤
      (Real.log 2 / 4) * (k : ℝ) ^ 2 :=
    hlog_succ_bound.trans (mul_le_mul_of_nonneg_left hkle (by positivity))
  have hpositive : 0 < Real.log 2 * (k : ℝ) ^ 2 :=
    mul_pos hlog2 (sq_pos_of_pos hkpos)
  nlinarith

/-- The `s`-th ordinary prime is bounded by a fixed quadratic polynomial in `s + 1`.
The constant is independent of `s` and no claim about 322 representations is made. -/
theorem nth_prime_le_quadratic :
    ∃ C : ℕ, 0 < C ∧ ∀ s : ℕ, Nat.nth Nat.Prime s ≤ C * (s + 1) ^ 2 := by
  obtain ⟨N, hN⟩ := eventually_primeCounting_square_ge
  let K := N + 2
  have hKpos : 0 < K := by dsimp [K]; omega
  refine ⟨K ^ 2, pow_pos hKpos _, ?_⟩
  intro s
  let k := K * (s + 1)
  have hNle : N ≤ k := by
    have : K ≤ k := Nat.le_mul_of_pos_right K (by omega : 0 < s + 1)
    dsimp [K] at *
    omega
  have hslt : s < k := by
    have : s + 1 ≤ k := Nat.le_mul_of_pos_left (s + 1) hKpos
    omega
  have hcount : s < Nat.count Nat.Prime (k ^ 2 + 1) := by
    change s < Nat.primeCounting (k ^ 2)
    exact lt_of_lt_of_le hslt (hN k hNle)
  have hprime : Nat.nth Nat.Prime s ≤ k ^ 2 := by
    have h := Nat.nth_lt_of_lt_count hcount
    omega
  calc
    Nat.nth Nat.Prime s ≤ k ^ 2 := hprime
    _ = K ^ 2 * (s + 1) ^ 2 := by dsimp [k]; ring

/-- Equivalently, the quadratic cutoff contains at least `s + 1` distinct primes. -/
theorem primeCounting_quadratic_lower :
    ∃ C : ℕ, 0 < C ∧ ∀ s : ℕ, s + 1 ≤ Nat.primeCounting (C * (s + 1) ^ 2) := by
  obtain ⟨C, hCpos, hC⟩ := nth_prime_le_quadratic
  refine ⟨C, hCpos, ?_⟩
  intro s
  have hcount : Nat.primeCounting (Nat.nth Nat.Prime s) = s + 1 := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime s + 1) = s + 1
    exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime s
  calc
    s + 1 = Nat.primeCounting (Nat.nth Nat.Prime s) := hcount.symm
    _ ≤ Nat.primeCounting (C * (s + 1) ^ 2) := Nat.monotone_primeCounting (hC s)

end PrimeQuant322

