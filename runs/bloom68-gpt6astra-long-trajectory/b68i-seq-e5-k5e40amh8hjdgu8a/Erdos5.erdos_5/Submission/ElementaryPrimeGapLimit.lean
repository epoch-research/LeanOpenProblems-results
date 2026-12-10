import FormalConjecturesUtil
import Submission.PrimeLogNormalization

/-!
# An elementary Chebyshev bound for normalized prime gaps

For every `c > 1 / log 2`, arbitrarily late prime gaps satisfy
`primeGap n / log n ≤ c`. The block multiplier is an arbitrary integer `M > 1`,
chosen so that `c * (M - 1) * log 2 > M`. Telescoping over `[n, M*n)` and the
Chebyshev bound contradict an eventual lower bound `c * log n` for every gap.

The real liminf is consequently a finite cluster value in `[0, 1 / log 2]`.
This is an unconditional existence result, not realization of every prescribed
constant. Only elementary Chebyshev bounds and logarithmic normalization are
used; no conjectural target theorem is imported.
-/

open Filter Real Finset
open scoped Topology

namespace ElementaryPrimeGapLimit

/-- The elementary Chebyshev estimate at the zero-indexed nth prime. -/
theorem nth_prime_mul_log_two_le (n : ℕ) :
    (Nat.nth Nat.Prime n : ℝ) * log 2 ≤
      ((n : ℝ) + 3) * log (Nat.nth Nat.Prime n : ℝ) := by
  have hp : (2 : ℝ) ≤ Nat.nth Nat.Prime n := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hl := PrimeLogNormalization.log_nth_prime_pos n
  have hlog : log ((Nat.nth Nat.Prime n : ℝ) + 1) ≤
      2 * log (Nat.nth Nat.Prime n : ℝ) := by
    calc
      log ((Nat.nth Nat.Prime n : ℝ) + 1) ≤
          log ((Nat.nth Nat.Prime n : ℝ) ^ 2) :=
        log_le_log (by positivity) (by nlinarith)
      _ = 2 * log (Nat.nth Nat.Prime n : ℝ) := by rw [log_pow]; norm_num
  have hpi := Chebyshev.pi_ge (Nat.nth Nat.Prime n)
  rw [PrimeLogNormalization.primeCounting_nth_prime, Nat.cast_add, Nat.cast_one] at hpi
  have hbound := (div_le_iff₀ hl).mp hpi
  nlinarith

/-- Consecutive prime gaps telescope on any finite interval of indices. -/
theorem sum_primeGap_Ico (m n : ℕ) (hmn : m ≤ n) :
    (∑ k ∈ Ico m n, (primeGap k : ℝ)) =
      (Nat.nth Nat.Prime n : ℝ) - (Nat.nth Nat.Prime m : ℝ) := by
  have hcast (k : ℕ) : (primeGap k : ℝ) =
      (Nat.nth Nat.Prime (k + 1) : ℝ) - (Nat.nth Nat.Prime k : ℝ) :=
    Nat.cast_sub ((Nat.nth_strictMono Nat.infinite_setOfPred_prime)
      (Nat.lt_succ_self k)).le
  simp_rw [hcast]
  rw [sum_Ico_eq_sub _ hmn,
    sum_range_sub (fun i : ℕ => (Nat.nth Nat.Prime i : ℝ)) n,
    sum_range_sub (fun i : ℕ => (Nat.nth Nat.Prime i : ℝ)) m]
  ring

/-- Logarithmic normalization along any fixed positive integer dilation. -/
theorem tendsto_log_nth_mul_div_log (M : ℕ) (hM : 0 < M) :
    Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime (M * n) : ℝ) / log (n : ℝ))
      atTop (𝓝 1) := by
  have hidx : StrictMono (fun n : ℕ => M * n) := by
    intro a b hab
    exact Nat.mul_lt_mul_of_pos_left hab hM
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => log (M : ℝ) / log (n : ℝ) + 1)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop hlog).add_const 1
  have hscale : Tendsto (fun n : ℕ => log ((M * n : ℕ) : ℝ) / log (n : ℝ))
      atTop (𝓝 1) := by
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnR : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [Nat.cast_mul, log_mul hM0 hn0, add_div, div_self (log_pos hnR).ne']
  have hm :=
    (PrimeLogNormalization.tendsto_log_nth_prime_div_log_index.comp
      hidx.tendsto_atTop).mul hscale
  simp only [Function.comp_def, mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hMn : (1 : ℝ) < (M * n : ℕ) := by
    exact_mod_cast (show 1 < M * n by nlinarith)
  exact div_mul_div_cancel₀ (log_pos hMn).ne'

/-- The normalized Chebyshev upper bound for a block with multiplier `M`. -/
theorem tendsto_chebyshev_block_bound (M : ℕ) (hM : 0 < M) :
    Tendsto (fun n : ℕ => ((M : ℝ) + 3 / (n : ℝ)) *
      (log (Nat.nth Nat.Prime (M * n) : ℝ) / log (n : ℝ))) atTop (𝓝 (M : ℝ)) := by
  have hfirst : Tendsto (fun n : ℕ => (M : ℝ) + 3 / (n : ℝ)) atTop (𝓝 (M : ℝ)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa using hfirst.mul (tendsto_log_nth_mul_div_log M hM)

/-- Any block multiplier satisfying the strict numerical inequality gives
arbitrarily late normalized gaps at most `c`. -/
theorem frequently_normalizedGap_le_of_block (c : ℝ) (hc : 0 ≤ c)
    (M : ℕ) (hM : 1 < M) (hblock : (M : ℝ) < c * ((M : ℝ) - 1) * log 2) :
    ∃ᶠ n : ℕ in atTop, (primeGap n : ℝ) / log (n : ℝ) ≤ c := by
  by_contra h
  have he : ∀ᶠ n : ℕ in atTop, c < (primeGap n : ℝ) / log (n : ℝ) := by
    simpa only [not_le] using (not_frequently.mp h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hbound : ∀ᶠ n : ℕ in atTop,
      c * ((M : ℝ) - 1) * log 2 ≤ ((M : ℝ) + 3 / (n : ℝ)) *
        (log (Nat.nth Nat.Prime (M * n) : ℝ) / log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hnN : N ≤ n := (le_max_left N 2).trans hn
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hnR : (1 : ℝ) < n := by exact_mod_cast hn2
    have hnpos : (0 : ℝ) < n := lt_trans zero_lt_one hnR
    have hlog : 0 < log (n : ℝ) := log_pos hnR
    have hnMn : n ≤ M * n := by nlinarith
    have hsum : (∑ k ∈ Ico n (M * n), c * log (n : ℝ)) ≤
        ∑ k ∈ Ico n (M * n), (primeGap k : ℝ) := by
      apply sum_le_sum
      intro k hk
      have hnk : n ≤ k := (mem_Ico.mp hk).1
      have hk2 : (1 : ℝ) < k := hnR.trans_le (by exact_mod_cast hnk)
      have hkbound := (lt_div_iff₀ (log_pos hk2)).mp (hN k (hnN.trans hnk))
      have hlognk : log (n : ℝ) ≤ log (k : ℝ) :=
        log_le_log hnpos (by exact_mod_cast hnk)
      exact (mul_le_mul_of_nonneg_left hlognk hc).trans hkbound.le
    rw [sum_primeGap_Ico n (M * n) hnMn] at hsum
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hcard : ((M * n - n : ℕ) : ℝ) = ((M : ℝ) - 1) * (n : ℝ) := by
      rw [Nat.cast_sub hnMn, Nat.cast_mul]
      ring
    rw [hcard] at hsum
    have hP : 0 ≤ (Nat.nth Nat.Prime n : ℝ) := Nat.cast_nonneg _
    have hpbound : (c * ((M : ℝ) - 1)) * ((n : ℝ) * log (n : ℝ)) ≤
        (Nat.nth Nat.Prime (M * n) : ℝ) := by nlinarith
    have htwo : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have hprod := (mul_le_mul_of_nonneg_right hpbound htwo.le).trans
      (nth_prime_mul_log_two_le (M * n))
    have hden : 0 < (n : ℝ) * log (n : ℝ) := mul_pos hnpos hlog
    have hratio : c * ((M : ℝ) - 1) * log 2 ≤
        (((M * n : ℕ) : ℝ) + 3) * log (Nat.nth Nat.Prime (M * n) : ℝ) /
          ((n : ℝ) * log (n : ℝ)) := by
      apply (le_div_iff₀ hden).mpr
      nlinarith [hprod]
    have hid : (((M * n : ℕ) : ℝ) + 3) *
        log (Nat.nth Nat.Prime (M * n) : ℝ) / ((n : ℝ) * log (n : ℝ)) =
        ((M : ℝ) + 3 / (n : ℝ)) *
          (log (Nat.nth Nat.Prime (M * n) : ℝ) / log (n : ℝ)) := by
      push_cast
      field_simp
    exact hid ▸ hratio
  have hlimit : c * ((M : ℝ) - 1) * log 2 ≤ M :=
    ge_of_tendsto (tendsto_chebyshev_block_bound M (by omega)) hbound
  exact (not_le_of_gt hblock) hlimit

/-- For each constant strictly larger than `1 / log 2`, normalized prime gaps
are at most that constant infinitely often. This is unconditional. -/
theorem frequently_normalizedGap_le (c : ℝ) (hc : 1 / log 2 < c) :
    ∃ᶠ n : ℕ in atTop, (primeGap n : ℝ) / log (n : ℝ) ≤ c := by
  have htwo : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hcpos : 0 < c := (div_pos zero_lt_one htwo).trans hc
  have hcone : 1 < c * log 2 := (div_lt_iff₀ htwo).mp hc
  have hden : 0 < c * log 2 - 1 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 : ℝ) (c * log 2 / (c * log 2 - 1)))
  have hMone : 1 < M := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hM)
  have hratio : c * log 2 / (c * log 2 - 1) < M :=
    lt_of_le_of_lt (le_max_right _ _) hM
  have hblock : (M : ℝ) < c * ((M : ℝ) - 1) * log 2 := by
    have hmul := (div_lt_iff₀ hden).mp hratio
    nlinarith
  exact frequently_normalizedGap_le_of_block c hcpos.le M hMone hblock

/-- Normalized gaps are nonnegative even at the exceptional indices `0` and `1`,
where Lean's logarithm and division conventions make the quotient zero. -/
theorem normalizedGap_nonneg (n : ℕ) : 0 ≤ (primeGap n : ℝ) / log (n : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg n)

private theorem normalizedGap_isBoundedUnder_ge :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ)) :=
  isBoundedUnder_of ⟨0, normalizedGap_nonneg⟩

private theorem normalizedGap_isCoboundedUnder_ge :
    IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ)) :=
  IsCoboundedUnder.of_frequently_le
    (frequently_normalizedGap_le (1 / log 2 + 1) (by linarith))

/-- The real liminf of normalized prime gaps lies in the elementary Chebyshev
interval `[0, 1 / log 2]`. -/
theorem liminf_normalizedGap_mem_Icc :
    liminf (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ)) atTop ∈
      Set.Icc (0 : ℝ) (1 / log 2) := by
  constructor
  · exact le_liminf_of_le normalizedGap_isCoboundedUnder_ge
      (Eventually.of_forall normalizedGap_nonneg)
  · apply le_of_forall_gt_imp_ge_of_dense
    intro c hc
    exact liminf_le_of_frequently_le (frequently_normalizedGap_le c hc)
      normalizedGap_isBoundedUnder_ge

/-- The finite real liminf is an actual cluster point, not a default value of
an unbounded conditional infimum. -/
theorem mapClusterPt_liminf_normalizedGap :
    MapClusterPt
      (liminf (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ)) atTop)
      atTop (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ)) :=
  MapClusterPt.liminf normalizedGap_isCoboundedUnder_ge normalizedGap_isBoundedUnder_ge

/-- There is an increasing sequence of prime indices whose normalized gaps
converge to a finite value in `[0, 1 / log 2]`. No particular value is prescribed. -/
theorem exists_finite_limit_in_Icc_zero_inv_log_two :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1 / log 2 ∧ ∃ n : ℕ → ℕ,
      StrictMono n ∧
        Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i : ℝ)) atTop (𝓝 C) := by
  exact ⟨_, liminf_normalizedGap_mem_Icc.1, liminf_normalizedGap_mem_Icc.2,
    mapClusterPt_liminf_normalizedGap.tendsto_subseq⟩

private theorem inv_log_two_lt_two : 1 / log (2 : ℝ) < 2 := by
  apply (div_lt_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  linarith [Real.log_two_gt_d9]

/-- The original infinitely-often bound by two follows from the general result. -/
theorem frequently_normalizedGap_le_two :
    ∃ᶠ n : ℕ in atTop, (primeGap n : ℝ) / log (n : ℝ) ≤ 2 :=
  frequently_normalizedGap_le 2 inv_log_two_lt_two

/-- In particular, retain the original finite cluster bound by two. -/
theorem exists_finite_limit_in_Icc_zero_two :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 2 ∧ ∃ n : ℕ → ℕ,
      StrictMono n ∧
        Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i : ℝ)) atTop (𝓝 C) := by
  obtain ⟨C, hC0, hC, hn⟩ := exists_finite_limit_in_Icc_zero_inv_log_two
  exact ⟨C, hC0, hC.trans inv_log_two_lt_two.le, hn⟩


end ElementaryPrimeGapLimit
