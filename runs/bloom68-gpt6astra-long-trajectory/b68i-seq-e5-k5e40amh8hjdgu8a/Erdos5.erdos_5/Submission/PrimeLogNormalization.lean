import FormalConjecturesUtil

/-!
# Logarithmic normalization of the nth prime

This file uses the elementary Chebyshev lower bound, not the prime number theorem.
It does not import `Submission.Spec` and does not address the existence of any
specified limit point of normalized prime gaps.

Write `p_n = Nat.nth Nat.Prime n`, so `p_0 = 2`. The exact identity
`π(p_n) = n + 1`, together with `Chebyshev.pi_ge` and
`log (p_n + 1) ≤ 2 * log p_n`, gives
`p_n ≤ (4 / log 2) * n * log p_n` for `n ≥ 1`.
Taking logarithms and using `n ≤ p_n` squeezes `log n / log p_n`
between `1 - (log (4 / log 2) + log (log p_n)) / log p_n` and `1`.
The error tends to zero; taking reciprocals proves the requested normalization.
Multiplication by these ratios then transfers finite prime-gap limits in both
directions, preserving the same subsequence.
-/

open Filter Real
open scoped Topology

namespace PrimeLogNormalization

/-- The prime-counting function at the zero-indexed nth prime. -/
theorem primeCounting_nth_prime (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  simp only [Nat.prime_nth_prime, ↓reduceIte]
  rw [← Nat.primeCounting', Nat.primeCounting'_nth_eq]

/-- The logarithm of the nth prime is strictly positive, including at index zero. -/
theorem log_nth_prime_pos (n : ℕ) : 0 < log (Nat.nth Nat.Prime n : ℝ) := by
  apply log_pos
  exact_mod_cast (Nat.prime_nth_prime n).one_lt

/-- An elementary bound sufficient for logarithmic growth. -/
theorem nth_prime_le_mul_log (n : ℕ) (hn : 1 ≤ n) :
    (Nat.nth Nat.Prime n : ℝ) ≤ (4 / log 2) * n * log (Nat.nth Nat.Prime n : ℝ) := by
  have hp : (2 : ℝ) ≤ Nat.nth Nat.Prime n := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_nth_prime_pos n
  have htwo : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlog : log ((Nat.nth Nat.Prime n : ℝ) + 1) ≤
      2 * log (Nat.nth Nat.Prime n : ℝ) := by
    calc
      log ((Nat.nth Nat.Prime n : ℝ) + 1) ≤
          log ((Nat.nth Nat.Prime n : ℝ) ^ 2) :=
        log_le_log (by positivity) (by nlinarith)
      _ = 2 * log (Nat.nth Nat.Prime n : ℝ) := by rw [log_pow]; norm_num
  have hpi := Chebyshev.pi_ge (Nat.nth Nat.Prime n)
  rw [primeCounting_nth_prime, Nat.cast_add, Nat.cast_one] at hpi
  have hbound := (div_le_iff₀ hl).mp hpi
  have hmul : (Nat.nth Nat.Prime n : ℝ) * log 2 ≤
      4 * n * log (Nat.nth Nat.Prime n : ℝ) := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) hl.le]
  calc
    (Nat.nth Nat.Prime n : ℝ) ≤
        (4 * n * log (Nat.nth Nat.Prime n : ℝ)) / log 2 := (le_div_iff₀ htwo).mpr hmul
    _ = (4 / log 2) * n * log (Nat.nth Nat.Prime n : ℝ) := by ring

/-- The logarithms of the nth primes tend to infinity. -/
theorem tendsto_log_nth_prime_atTop :
    Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop)

/-- The reciprocal logarithmic normalization, proved by squeezing. -/
theorem tendsto_log_index_div_log_nth_prime :
    Tendsto (fun n : ℕ => log (n : ℝ) / log (Nat.nth Nat.Prime n : ℝ))
      atTop (𝓝 1) := by
  let C : ℝ := 4 / log 2
  have hC : 0 < C := div_pos (by norm_num) (log_pos (by norm_num))
  have hsmall : Tendsto
      (fun n : ℕ => (log C + log (log (Nat.nth Nat.Prime n : ℝ))) /
        log (Nat.nth Nat.Prime n : ℝ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun n : ℕ => log C / log (Nat.nth Nat.Prime n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_nth_prime_atTop
    have hl := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_log_nth_prime_atTop
    simpa only [Function.comp_def, id_eq, add_div, add_zero] using hc.add hl
  have hlower : Tendsto
      (fun n : ℕ => 1 - (log C + log (log (Nat.nth Nat.Prime n : ℝ))) /
        log (Nat.nth Nat.Prime n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hp : 0 < (Nat.nth Nat.Prime n : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime n).pos
    have hl := log_nth_prime_pos n
    have hb := log_le_log hp (nth_prime_le_mul_log n hn)
    change log (Nat.nth Nat.Prime n : ℝ) ≤
      log (C * n * log (Nat.nth Nat.Prime n : ℝ)) at hb
    rw [log_mul (mul_ne_zero hC.ne' hnR.ne') hl.ne', log_mul hC.ne' hnR.ne'] at hb
    apply (le_div_iff₀ hl).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hl.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    apply (div_le_one (log_nth_prime_pos n)).mpr
    apply log_le_log hnR
    exact_mod_cast (show n ≤ Nat.nth Nat.Prime n by
      have := Nat.add_two_le_nth_prime n
      omega)

/-- Logarithmic growth of the nth prime, using only elementary Chebyshev bounds. -/
theorem tendsto_log_nth_prime_div_log_index :
    Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n : ℝ) / log (n : ℝ))
      atTop (𝓝 1) := by
  simpa only [inv_div, inv_one] using
    tendsto_log_index_div_log_nth_prime.inv₀ (by norm_num)

/-- Along any indices tending to infinity, the two prime-gap normalizations have
exactly the same finite limits. The numerator is the global `primeGap` definition. -/
theorem tendsto_primeGap_div_log_iff
    {α : Type*} {l : Filter α} {k : α → ℕ} (hk : Tendsto k l atTop) {c : ℝ} :
    Tendsto (fun i => (primeGap (k i) : ℝ) / log (k i : ℝ)) l (𝓝 c) ↔
      Tendsto (fun i => (primeGap (k i) : ℝ) /
        log (Nat.nth Nat.Prime (k i) : ℝ)) l (𝓝 c) := by
  constructor
  · intro h
    have hm := h.mul (tendsto_log_index_div_log_nth_prime.comp hk)
    simp only [mul_one, Function.comp_def] at hm
    refine hm.congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop 2)] with i hi
    have hki : (1 : ℝ) < k i := by exact_mod_cast (show 1 < k i from hi)
    exact div_mul_div_cancel₀ (log_pos hki).ne'
  · intro h
    have hm := h.mul (tendsto_log_nth_prime_div_log_index.comp hk)
    simp only [mul_one, Function.comp_def] at hm
    exact hm.congr' (Eventually.of_forall fun i =>
      div_mul_div_cancel₀ (log_nth_prime_pos (k i)).ne')

/-- In particular, transfer preserves the same strictly increasing subsequence. -/
theorem tendsto_primeGap_div_log_iff_of_strictMono
    {k : ℕ → ℕ} (hk : StrictMono k) {c : ℝ} :
    Tendsto (fun i => (primeGap (k i) : ℝ) / log (k i : ℝ)) atTop (𝓝 c) ↔
      Tendsto (fun i => (primeGap (k i) : ℝ) /
        log (Nat.nth Nat.Prime (k i) : ℝ)) atTop (𝓝 c) :=
  tendsto_primeGap_div_log_iff hk.tendsto_atTop

/-- Existence of a subsequence with a given finite limit is independent of the
choice between `log n` and `log p_n` as denominator. -/
theorem subsequential_primeGap_limits_iff (c : ℝ) :
    (∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun i => (primeGap (k i) : ℝ) / log (k i : ℝ)) atTop (𝓝 c)) ↔
    (∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun i => (primeGap (k i) : ℝ) /
        log (Nat.nth Nat.Prime (k i) : ℝ)) atTop (𝓝 c)) := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (tendsto_primeGap_div_log_iff_of_strictMono hk).mp h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (tendsto_primeGap_div_log_iff_of_strictMono hk).mpr h⟩

/-- Equivalence of finite cluster points for the two normalizations. -/
theorem mapClusterPt_primeGap_div_log_iff (c : ℝ) :
    MapClusterPt c atTop (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ)) ↔
      MapClusterPt c atTop (fun n : ℕ => (primeGap n : ℝ) /
        log (Nat.nth Nat.Prime n : ℝ)) := by
  constructor
  · intro h
    obtain ⟨k, hk, ht⟩ := h.tendsto_subseq
    exact MapClusterPt.of_comp hk.tendsto_atTop
      ((tendsto_primeGap_div_log_iff_of_strictMono hk).mp ht).mapClusterPt
  · intro h
    obtain ⟨k, hk, ht⟩ := h.tendsto_subseq
    exact MapClusterPt.of_comp hk.tendsto_atTop
      ((tendsto_primeGap_div_log_iff_of_strictMono hk).mpr ht).mapClusterPt

/-- The sets of finite prime-gap limit points for the two denominators are equal.
This does not assert that any particular nonnegative real belongs to either set. -/
theorem finite_primeGap_limitPointSet_eq :
    {c : ℝ | MapClusterPt c atTop (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ))} =
    {c : ℝ | MapClusterPt c atTop (fun n : ℕ => (primeGap n : ℝ) /
      log (Nat.nth Nat.Prime n : ℝ))} := by
  ext c
  exact mapClusterPt_primeGap_div_log_iff c

end PrimeLogNormalization

