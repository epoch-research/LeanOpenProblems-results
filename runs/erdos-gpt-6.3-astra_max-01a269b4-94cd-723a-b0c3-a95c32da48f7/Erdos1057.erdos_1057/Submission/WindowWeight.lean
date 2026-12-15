import Submission.Window

namespace Erdos1057

open Finset Filter

/-- Below `n^A`, the `K`th root of each prime costs at most `√n`.
The remaining reciprocal weights are bounded by a harmonic sum. -/
private lemma window_weight_small {n A K : ℕ} (hA : 0 < A) (hK : K = 2 * A)
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p ∧ p ≤ n ^ A) :
    (∑ p ∈ S, (p : ℝ) ^ (1 / (K : ℝ) - 1)) ≤
      Real.sqrt n * (1 + (A : ℝ) * Real.log n) := by
  have hK0 : 0 < K := hK.symm ▸ by positivity
  calc
    _ ≤ ∑ p ∈ S, Real.sqrt n * (p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp0, hpn⟩ := hS p hp
      have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp0
      rw [Real.rpow_sub_one hp'.ne', div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [one_div, Real.rpow_inv_le_iff_of_pos hp'.le (by positivity) (Nat.cast_pos.mpr hK0),
        Real.rpow_natCast, hK, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact_mod_cast hpn
    _ ≤ ∑ p ∈ Icc 1 (n ^ A), Real.sqrt n * (p : ℝ)⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ by positivity
      exact fun p hp ↦ mem_Icc.mpr (hS p hp)
    _ = Real.sqrt n * (harmonic (n ^ A) : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast]
    _ ≤ Real.sqrt n * (1 + Real.log ((n ^ A : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Nat.cast_pow, Real.log_pow]

/-- For sufficiently large `n`, the harmonic estimate and one unit of
weight for each of at most `3*n` bins fit into `log (n^n)`. -/
private lemma window_weight_total {A n : ℕ} (hA : 0 < A) (hn : (4 * A) ^ 2 ≤ n)
    (hlog : 10 ≤ Real.log n) :
    Real.sqrt n * (1 + (A : ℝ) * Real.log n) + 3 * (n : ℝ) ≤
      Real.log ((n ^ n : ℕ) : ℝ) := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hs : 4 * (A : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hb : Real.sqrt n * (A : ℝ) ≤ (n : ℝ) / 4 := by
    linarith only [Real.sq_sqrt (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg n)]
  have hs' := (le_mul_of_one_le_right (Real.sqrt_nonneg n) hA').trans hb
  rw [Nat.cast_pow, Real.log_pow]
  linarith only [hs', mul_le_mul_of_nonneg_right hb (Real.log_natCast_nonneg n),
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]

/-- At the lower endpoint of bin `j`, the weight already pays for the
cardinality threshold of the window with `w = j + 1`. -/
private lemma window_weight_term {M K n j p : ℕ} (hM : 2 ≤ M) (hK : 2 * M ≤ K)
    (hn : 0 < n) (hj : 2 * M ≤ j) (hp : n ^ (M * j) ≤ p) :
    (p : ℝ) ^ (1 / (K : ℝ) - 1) ≤ ((n : ℝ) ^ ((M - 1) * (j + 1)))⁻¹ := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hK' : (2 : ℝ) * M ≤ K := by exact_mod_cast hK
  have hj' : (2 : ℝ) * M ≤ j := by exact_mod_cast hj
  have hM0 : 0 < M := by omega
  have hK0 : 0 < K := by omega
  have hneg : 1 / (K : ℝ) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ (by positivity)]
    linarith only [hM', hK']
  have he : ((M * j : ℕ) : ℝ) * (1 / (K : ℝ) - 1) ≤
      -(((M - 1) * (j + 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (show 1 ≤ M by omega)]
    calc
      _ ≤ (M : ℝ) * j * (1 / (2 * (M : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub (one_div_le_one_div_of_le (by positivity) hK')
          le_rfl) (by positivity)
      _ = (j : ℝ) / 2 - (M : ℝ) * j := by field_simp
      _ ≤ _ := by linarith only [hj']
  calc
    _ ≤ ((n : ℝ) ^ (M * j)) ^ (1 / (K : ℝ) - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hp) hneg
    _ = (n : ℝ) ^ (((M * j : ℕ) : ℝ) * (1 / (K : ℝ) - 1)) :=
      (Real.rpow_natCast_mul (Nat.cast_nonneg n) _ _).symm
    _ ≤ (n : ℝ) ^ (-(((M - 1) * (j + 1) : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) he
    _ = _ := by rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast]

private lemma window_weight_bin {M K n L j : ℕ} (hM : 2 ≤ M) (hK : 2 * M ≤ K)
    (hn : 0 < n) (hwin : ¬PrimeWindow M n) (hL : 0 < L) (hL' : L ≤ (n ^ n) ^ 2)
    (hj : 2 * M ≤ j) (hj' : j < 3 * n) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ n ^ (M * j) ≤ p ∧ p ≤ n ^ (M * (j + 1)) ∧ p - 1 ∣ L) :
    (∑ p ∈ B, (p : ℝ) ^ (1 / (K : ℝ) - 1)) ≤ 1 := by
  have hc : B.card < n ^ ((M - 1) * (j + 1)) := by
    apply not_le.mp
    intro hc
    refine hwin ⟨L, j + 1, hL, hL', by omega, hj', B, hc, ?_⟩
    intro p hp
    obtain ⟨hpr, -, hhi, hd⟩ := hB p hp
    exact ⟨hpr, hhi, hd⟩
  calc
    _ ≤ ∑ _p ∈ B, ((n : ℝ) ^ ((M - 1) * (j + 1)))⁻¹ :=
      sum_le_sum fun p hp ↦ window_weight_term hM hK hn hj (hB p hp).2.1
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast hc.le

/-- Group the large primes by the integer part of their logarithm to
base `n^M`. The divisor condition bounds the number of possible bins. -/
private lemma window_weight_large {M K n L : ℕ} (hM : 2 ≤ M) (hK : 2 * M ≤ K)
    (hn : 3 ≤ n) (hwin : ¬PrimeWindow M n) (hL : 0 < L) (hL' : L ≤ (n ^ n) ^ 2)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ n ^ (2 * M * M) < p ∧ p - 1 ∣ L) :
    (∑ p ∈ S, (p : ℝ) ^ (1 / (K : ℝ) - 1)) ≤ 3 * (n : ℝ) := by
  have hn0 : 0 < n := by omega
  have hbase : 1 < n ^ M := Nat.one_lt_pow (by omega) (by omega)
  let bin := Nat.log (n ^ M)
  have hcover : ∀ p ∈ S, bin p ∈ Ico (2 * M) (3 * n) := by
    intro p hp
    obtain ⟨hpr, hlo, hd⟩ := hS p hp
    refine mem_Ico.mpr ⟨Nat.le_log_of_pow_le hbase ?_, Nat.log_lt_of_lt_pow hpr.ne_zero ?_⟩
    · rw [← pow_mul, show M * (2 * M) = 2 * M * M by ring]
      exact hlo.le
    · have hpL := (Nat.le_of_dvd hL hd).trans hL'
      calc
        p ≤ (n ^ n) ^ 2 + 1 := by omega
        _ < (n ^ n) ^ 2 * n := by
          have hpos : 1 ≤ (n ^ n) ^ 2 := Nat.pow_pos (Nat.pow_pos hn0)
          nlinarith only [hpos, hn]
        _ ≤ _ := by
          rw [← pow_mul, ← pow_succ, ← pow_mul]
          exact Nat.pow_le_pow_right hn0 (by nlinarith only [hM, hn])
  rw [← sum_fiberwise_of_maps_to hcover]
  calc
    _ ≤ ∑ _j ∈ Ico (2 * M) (3 * n), (1 : ℝ) := by
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨hjlo, hjhi⟩ := mem_Ico.mp hj
      refine window_weight_bin hM hK hn0 hwin hL hL' hjlo hjhi _ ?_
      intro p hp
      obtain ⟨hpS, he⟩ := mem_filter.mp hp
      obtain ⟨hpr, -, hd⟩ := hS p hpS
      refine ⟨hpr, ?_, ?_, hd⟩
      · rw [← he, pow_mul]
        exact Nat.pow_log_le_self _ hpr.ne_zero
      · rw [← he, pow_mul]
        exact (Nat.lt_pow_succ_log_self hbase p).le
    _ = ((Ico (2 * M) (3 * n)).card : ℝ) := by simp
    _ ≤ _ := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le (3 * n) (2 * M)

/-- In the absence of a prime window, every admissible modulus has small
prime weight, uniformly for all sufficiently large `n`. -/
theorem weight_of_no_window {M : ℕ} (hM : 2 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ¬PrimeWindow M n → ∀ L : ℕ, 0 < L → L ≤ (n^n)^2 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p-1 ∣ L) →
        (∑ p ∈ P, (p : ℝ) ^ (1 / ((4*M*M : ℕ) : ℝ) - 1)) ≤ Real.log ((n^n : ℕ) : ℝ) := by
  let A := 2 * M * M
  let K := 4 * M * M
  have hA : 0 < A := by unfold A; positivity
  have hK : K = 2 * A := by unfold K A; ring
  have hK' : 2 * M ≤ K := by unfold K; nlinarith
  have hlog : ∀ᶠ n : ℕ in atTop, 10 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 10)
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop ((4 * A) ^ 2), hlog]
    with n hn hsize hlogn
  intro hwin L hL hL' P hP
  rw [← sum_filter_add_sum_filter_not P (fun p ↦ p ≤ n ^ A)]
  refine (add_le_add ?_ ?_).trans (window_weight_total hA hsize hlogn)
  · refine window_weight_small hA hK _ ?_
    intro p hp
    obtain ⟨hpP, hlo⟩ := mem_filter.mp hp
    exact ⟨(hP p hpP).1.pos, hlo⟩
  · refine window_weight_large hM hK' hn hwin hL hL' _ ?_
    intro p hp
    obtain ⟨hpP, hhi⟩ := mem_filter.mp hp
    exact ⟨(hP p hpP).1, lt_of_not_ge hhi, (hP p hpP).2⟩

end Erdos1057
