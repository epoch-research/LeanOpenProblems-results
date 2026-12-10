import Submission.Root975Transfer

/-!
# Conditional quadratic transfer for Erdős 975

This independent module uses the literal source sum and small-divisor cutoff
from `Balanced975Reduction`. It imports no conjecture statement.

The new ingredient is a divisor-pairing estimate: for an eventually positive
quadratic, the difference between the divisor count and twice the count of
divisors at most `n` is supported on divisors `q` with `n ≤ B*q` and `q ≤ B*n`.
Switching the two sums and counting complete residue periods bounds the total
error by a constant times the root sum at `B*N`, plus a fixed finite prefix.

Main results:
* `quadratic_divisor_error_bound`: the explicit band-count error estimate.
* `quadratic_source_limit_of_root_bounds`: linear root-sum bound plus
  root-harmonic asymptotics imply the source limit `2*A`.
* `quadratic_source_limit_of_meanRootCount`: a mean root count implies that limit.
* `completeQuadraticTransfer` and `erdos975_quadratic_of_meanRootCount`:
  positive-limit forms with the original source expression written literally.

All root-count distribution hypotheses are explicit. In particular, this
module does not assert a root mean for arbitrary irreducible polynomials.
-/

open Filter Real Polynomial Finset
open scoped Topology

namespace Quadratic975Transfer

/-- The integer leading coefficient is at least one, not merely nonzero. -/
theorem leadingCoeff_ge_one (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) : 1 ≤ f.leadingCoeff := by
  have h := (Balanced975Reduction.leadingCoeff_pos_iff_eventual f (by omega)).mpr hpos
  omega

/-- The usual quadratic growth limit, with the actual leading coefficient. -/
theorem quadratic_ratio_tendsto (f : ℤ[X]) (hd : f.natDegree = 2) :
    Tendsto (fun n : ℕ ↦ ((f.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (f.leadingCoeff : ℝ)) := by
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hdP : P.natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)), hd]
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have hdeg : P.degree = (X ^ 2 : ℝ[X]).degree := by
    rw [degree_eq_natDegree hP, hdP]
    simp
  have hlc : P.leadingCoeff = (f.leadingCoeff : ℝ) :=
    leadingCoeff_map_of_injective (Int.cast_injective (α := ℝ)) f
  have heval (n : ℕ) : P.eval (n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    simpa only [Int.cast_natCast] using Balanced975Reduction.real_eval f (n : ℤ)
  have h := (P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (X ^ 2) hdeg).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, eval_pow, eval_X, leadingCoeff_X_pow,
    div_one, hlc, heval] using h

/-- Two-sided quadratic growth in natural arithmetic. The lower bound also
covers a monic quadratic with a negative linear coefficient. -/
theorem exists_quadratic_bounds (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n ∧ n * n ≤ B * (f.eval (n : ℤ)).natAbs ∧
        (f.eval (n : ℤ)).natAbs ≤ B * n * n := by
  have ha : 1 ≤ f.leadingCoeff := leadingCoeff_ge_one f hd hpos
  have haR : (1 : ℝ) ≤ f.leadingCoeff := by exact_mod_cast ha
  let B : ℕ := f.leadingCoeff.natAbs + 2
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hBR : (B : ℝ) = (f.leadingCoeff : ℝ) + 2 := by
    have haabs : (f.leadingCoeff.natAbs : ℝ) = (f.leadingCoeff : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ f.leadingCoeff)]
    simp only [B, Nat.cast_add, Nat.cast_ofNat, haabs]
  have hlim := quadratic_ratio_tendsto f hd
  have hlo := hlim.eventually_const_lt (show (1 / 2 : ℝ) < f.leadingCoeff by linarith)
  have hhi := hlim.eventually_lt_const (show (f.leadingCoeff : ℝ) < B by linarith)
  refine ⟨B, by omega, ?_⟩
  filter_upwards [hlo, hhi, (Balanced975Reduction.positivity_iff_natural f).mp hpos,
    eventually_gt_atTop (0 : ℕ)] with n hnlo hnhi hnpos hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR
  have heval : ((f.eval (n : ℤ)).natAbs : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ f.eval (n : ℤ))]
  have hlow : (n : ℝ) ^ 2 ≤ 2 * (f.eval (n : ℤ)).natAbs := by
    rw [heval]
    have h := (lt_div_iff₀ hs).mp hnlo
    linarith
  have hupp : ((f.eval (n : ℤ)).natAbs : ℝ) ≤ (B : ℝ) * (n : ℝ) ^ 2 := by
    rw [heval]
    exact ((div_lt_iff₀ hs).mp hnhi).le
  refine ⟨hn, ?_, ?_⟩
  · have hnat : n * n ≤ 2 * (f.eval (n : ℤ)).natAbs := by
      rw [pow_two] at hlow
      exact_mod_cast hlow
    exact hnat.trans (Nat.mul_le_mul_right _ hB)
  · rw [pow_two, ← mul_assoc] at hupp
    exact_mod_cast hupp

/-- Irreducibility in degree two excludes every integer root. The transfer
below only needs eventual nonvanishing, so it also handles reducible inputs
whenever the explicit analytic hypotheses happen to hold. -/
theorem irreducible_eval_ne_zero (f : ℤ[X]) (hd : f.natDegree = 2)
    (hirr : Irreducible f) (n : ℤ) : f.eval n ≠ 0 :=
  hirr.not_isRoot_of_natDegree_ne_one (by omega)

/-- Divisors in a fixed multiplicative band around the individual index. -/
noncomputable def bandAt (f : ℤ[X]) (B n : ℕ) : ℕ :=
  ((f.eval (n : ℤ)).natAbs.divisors.filter
    (fun q ↦ q ≤ B * n ∧ n ≤ B * q)).card

/-- A divisor-pair discrepancy is supported in the band. This identity-based
bound includes squares and overlap of the two small-factor regions. -/
theorem divisor_pairing_band_bound (m n B : ℕ) (hn : 0 < n) (hB : 1 ≤ B)
    (hlo : n * n ≤ B * m) (hhi : m ≤ B * n * n) :
    |(m.divisors.card : ℝ) -
      2 * ((m.divisors.filter (fun q ↦ q ≤ n)).card : ℝ)| ≤
        ((m.divisors.filter (fun q ↦ q ≤ B * n ∧ n ≤ B * q)).card : ℝ) := by
  classical
  have hsmall : ∀ q ∈ m.divisors, q ≤ n → m / q ≤ n →
      q ≤ B * n ∧ n ≤ B * q := by
    intro q hq hqn hvn
    have hprod : q * (m / q) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq)
    refine ⟨hqn.trans (Nat.le_mul_of_pos_left n (by omega)), ?_⟩
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    calc
      n * n ≤ B * m := hlo
      _ = (B * q) * (m / q) := by rw [mul_assoc, hprod]
      _ ≤ (B * q) * n := Nat.mul_le_mul_left _ hvn
  have hlarge : ∀ q ∈ m.divisors, n < q → n < m / q →
      q ≤ B * n ∧ n ≤ B * q := by
    intro q hq hnq hnv
    have hprod : q * (m / q) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq)
    refine ⟨?_, hnq.le.trans (Nat.le_mul_of_pos_left q (by omega))⟩
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    calc
      q * n ≤ q * (m / q) := Nat.mul_le_mul_left _ hnv.le
      _ = m := hprod
      _ ≤ (B * n) * n := hhi
  have hpoint : ∀ q ∈ m.divisors,
      |(1 : ℝ) - (if q ≤ n then 1 else 0) - (if m / q ≤ n then 1 else 0)| ≤
        if q ≤ B * n ∧ n ≤ B * q then 1 else 0 := by
    intro q hq
    by_cases hqsmall : q ≤ n <;> by_cases hvsmall : m / q ≤ n
    · simp [hqsmall, hvsmall, hsmall q hq hqsmall hvsmall]
    · simp only [hqsmall, hvsmall, if_true, if_false, sub_self, abs_zero]
      positivity
    · simp only [hqsmall, hvsmall, if_true, if_false, sub_zero, sub_self, abs_zero]
      positivity
    · simp [hqsmall, hvsmall, hlarge q hq (by omega) (by omega)]
  have hid : (m.divisors.card : ℝ) -
      2 * ((m.divisors.filter (fun q ↦ q ≤ n)).card : ℝ) =
      ∑ q ∈ m.divisors,
        ((1 : ℝ) - (if q ≤ n then 1 else 0) - (if m / q ≤ n then 1 else 0)) := by
    rw [sum_sub_distrib, sum_sub_distrib,
      Nat.sum_div_divisors m (fun q ↦ if q ≤ n then (1 : ℝ) else 0)]
    simp only [sum_const, sum_boole]
    ring
  rw [hid, ← sum_boole]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hpoint)

/-- Exact counting on a whole number of periods. -/
theorem rootRangeCount_mul (f : ℤ[X]) (q k : ℕ) (hq : 0 < q) :
    Root975Transfer.rootRangeCount f q (k * q) =
      k * Root975Transfer.rootCount f q := by
  classical
  have h := Root975Transfer.periodic_count_eq
    (fun n : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ)) q (k * q)
    (Root975Transfer.dvd_eval_periodic f q)
  simp only [Nat.mul_div_left k hq, Nat.mul_mod_left, Nat.count_zero, add_zero] at h
  simpa only [Nat.count_eq_card_filter_range, Root975Transfer.rootRangeCount,
    Root975Transfer.rootCount] using h

/-- Switching the two variables in the band leaves at most `B+1` complete
periods for each modulus. In particular, no harmonic-tail estimate is needed. -/
theorem bandSum_le_rootSum (f : ℤ[X]) (B N : ℕ) :
    (∑ n ∈ range (N + 1), (bandAt f B n : ℝ)) ≤
      ((B : ℝ) + 1) * Root975Transfer.rootSum f (B * N) := by
  classical
  have hat (n : ℕ) (hn : n ≤ N) :
      (bandAt f B n : ℝ) ≤ ∑ q ∈ Icc 1 (B * N),
        if n ≤ B * q ∧ (q : ℤ) ∣ f.eval (n : ℤ) then (1 : ℝ) else 0 := by
    rw [sum_boole]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨hqd, hqn, hnq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hqd,
      hqn.trans (Nat.mul_le_mul_left B hn)⟩,
        hnq, Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hqd)⟩
  have hqcount (q : ℕ) (hq : q ∈ Icc 1 (B * N)) :
      (∑ n ∈ range (N + 1),
        if n ≤ B * q ∧ (q : ℤ) ∣ f.eval (n : ℤ) then (1 : ℝ) else 0) ≤
          ((B : ℝ) + 1) * Root975Transfer.rootCount f q := by
    have hqpos : 0 < q := (mem_Icc.mp hq).1
    have hc : ((range (N + 1)).filter
        (fun n ↦ n ≤ B * q ∧ (q : ℤ) ∣ f.eval (n : ℤ))).card ≤
          Root975Transfer.rootRangeCount f q ((B + 1) * q) := by
      apply card_le_card
      intro n hn
      obtain ⟨_, hnq, hdvd⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hdvd⟩
      rw [add_mul, one_mul]
      omega
    rw [rootRangeCount_mul f q (B + 1) hqpos] at hc
    rw [sum_boole]
    exact_mod_cast hc
  calc
    (∑ n ∈ range (N + 1), (bandAt f B n : ℝ)) ≤
        ∑ n ∈ range (N + 1), ∑ q ∈ Icc 1 (B * N),
          if n ≤ B * q ∧ (q : ℤ) ∣ f.eval (n : ℤ) then (1 : ℝ) else 0 :=
      sum_le_sum (fun n hn ↦ hat n (by have := mem_range.mp hn; omega))
    _ = ∑ q ∈ Icc 1 (B * N), ∑ n ∈ range (N + 1),
          if n ≤ B * q ∧ (q : ℤ) ∣ f.eval (n : ℤ) then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ q ∈ Icc 1 (B * N),
          ((B : ℝ) + 1) * Root975Transfer.rootCount f q := sum_le_sum hqcount
    _ = ((B : ℝ) + 1) * Root975Transfer.rootSum f (B * N) := by
      rw [Root975Transfer.rootSum, mul_sum]

/-- An eventual pointwise error bound gives a bound on the partial sums,
with a fixed nonnegative prefix constant. -/
theorem eventually_abs_sum_le (a b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ᶠ n : ℕ in atTop, |a n| ≤ b n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      |∑ n ∈ range (N + 1), a n| ≤ K + ∑ n ∈ range (N + 1), b n := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨∑ n ∈ range M, |a n|, sum_nonneg (fun n _ ↦ abs_nonneg _), ?_⟩
  filter_upwards [eventually_ge_atTop M] with N hN
  have hsub : Ico M (N + 1) ⊆ range (N + 1) := by
    intro n hn
    exact mem_range.mpr (mem_Ico.mp hn).2
  calc
    |∑ n ∈ range (N + 1), a n| =
        |(∑ n ∈ range M, a n) + ∑ n ∈ Ico M (N + 1), a n| := by
      rw [sum_range_add_sum_Ico _ (by omega : M ≤ N + 1)]
    _ ≤ |∑ n ∈ range M, a n| + |∑ n ∈ Ico M (N + 1), a n| := abs_add_le _ _
    _ ≤ (∑ n ∈ range M, |a n|) + ∑ n ∈ Ico M (N + 1), |a n| :=
      add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
    _ ≤ (∑ n ∈ range M, |a n|) + ∑ n ∈ Ico M (N + 1), b n :=
      add_le_add_right (sum_le_sum fun n hn ↦ hM n (mem_Ico.mp hn).1) _
    _ ≤ (∑ n ∈ range M, |a n|) + ∑ n ∈ range (N + 1), b n :=
      add_le_add_right (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ hb n)) _

/-- The full quadratic hyperbola estimate, before assuming any root mean. -/
theorem quadratic_divisor_error_bound (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      |Balanced975Reduction.divisorSum f N - 2 * Balanced975Reduction.smallSum f N| ≤
        K + ((B : ℝ) + 1) * Root975Transfer.rootSum f (B * N) := by
  obtain ⟨B, hB, hgrowth⟩ := exists_quadratic_bounds f hd hpos
  have hpoint : ∀ᶠ n : ℕ in atTop,
      |((f.eval (n : ℤ)).natAbs.divisors.card : ℝ) -
        2 * (Balanced975Reduction.smallAt f n : ℝ)| ≤ (bandAt f B n : ℝ) := by
    filter_upwards [hgrowth] with n hn
    exact divisor_pairing_band_bound _ n B hn.1 hB hn.2.1 hn.2.2
  obtain ⟨K, hK, hsum⟩ := eventually_abs_sum_le _ _
    (fun n ↦ Nat.cast_nonneg (bandAt f B n)) hpoint
  refine ⟨B, hB, K, hK, ?_⟩
  filter_upwards [hsum] with N hN
  calc
    |Balanced975Reduction.divisorSum f N - 2 * Balanced975Reduction.smallSum f N| ≤
        K + ∑ n ∈ range (N + 1), (bandAt f B n : ℝ) := by
      simpa only [Balanced975Reduction.divisorSum, Balanced975Reduction.smallSum,
        sum_sub_distrib, ← mul_sum] using hN
    _ ≤ K + ((B : ℝ) + 1) * Root975Transfer.rootSum f (B * N) :=
      add_le_add_right (bandSum_le_rootSum f B N) K

/-- A linear mean bound for the root counts makes the quadratic hyperbola
error `O(N)`. The root bound is only required eventually. -/
theorem quadratic_divisor_error_linear (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (C : ℝ)
    (hR : ∀ᶠ Y : ℕ in atTop, Root975Transfer.rootSum f Y ≤ C * Y) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop,
      |Balanced975Reduction.divisorSum f N - 2 * Balanced975Reduction.smallSum f N| ≤
        D * N := by
  obtain ⟨B, hB, K, hK, hbound⟩ := quadratic_divisor_error_bound f hd hpos
  obtain ⟨M, hM⟩ := eventually_atTop.mp hR
  refine ⟨K + ((B : ℝ) + 1) * |C| * B, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop M, eventually_ge_atTop (1 : ℕ)]
    with N hN hMN hNpos
  have hRN : Root975Transfer.rootSum f (B * N) ≤ |C| * (B * N : ℕ) := by
    calc
      Root975Transfer.rootSum f (B * N) ≤ C * (B * N : ℕ) :=
        hM (B * N) (hMN.trans (Nat.le_mul_of_pos_left N (by omega)))
      _ ≤ |C| * (B * N : ℕ) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _)
  have hKN : K ≤ K * (N : ℝ) := by
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hNreal hK
  calc
    |Balanced975Reduction.divisorSum f N - 2 * Balanced975Reduction.smallSum f N| ≤
        K + ((B : ℝ) + 1) * Root975Transfer.rootSum f (B * N) := hN
    _ ≤ K * N + ((B : ℝ) + 1) * (|C| * (B * N : ℕ)) :=
      add_le_add hKN (mul_le_mul_of_nonneg_left hRN (by positivity))
    _ = (K + ((B : ℝ) + 1) * |C| * B) * N := by push_cast; ring

/-- A linear error is negligible for the exact `N * log N` normalization. -/
theorem linear_error_vanishes (e : ℕ → ℝ) (D : ℝ)
    (he : ∀ᶠ N : ℕ in atTop, |e N| ≤ D * N) :
    Tendsto (fun N : ℕ ↦ e N / ((N : ℝ) * log (N : ℝ))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦ D / log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero_norm' _ hlim
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with N hN hNpos
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hn hlog)]
  calc
    |e N| / ((N : ℝ) * log (N : ℝ)) ≤
        (D * N) / ((N : ℝ) * log (N : ℝ)) :=
      div_le_div_of_nonneg_right hN (mul_pos hn hlog).le
    _ = D / log (N : ℝ) := by field_simp

/-- No limit for a balanced contribution is assumed in degree two. -/
theorem quadratic_divisor_error_tendsto_zero (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (C : ℝ)
    (hR : ∀ᶠ Y : ℕ in atTop, Root975Transfer.rootSum f Y ≤ C * Y) :
    Tendsto (fun N : ℕ ↦
      (Balanced975Reduction.divisorSum f N - 2 * Balanced975Reduction.smallSum f N) /
        ((N : ℝ) * log (N : ℝ))) atTop (𝓝 0) := by
  obtain ⟨D, _, hD⟩ := quadratic_divisor_error_linear f hd hpos C hR
  exact linear_error_vanishes _ D hD

/-- The source's truncation of negative values changes only a fixed finite
prefix; no sign assumption is imposed at the initial indices. -/
theorem truncatedSum_divisorSum_fixed_prefix (f : ℤ[X])
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop,
      Balanced975Reduction.truncatedSum f N - Balanced975Reduction.divisorSum f N = K := by
  apply Balanced975Reduction.eventually_equal_partial_sums
  filter_upwards [Balanced975Reduction.truncation_eventually_same_summand f hpos]
    with n hn
  simp only [hn]

theorem truncation_error_tendsto_zero (f : ℤ[X])
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun N : ℕ ↦
      (Balanced975Reduction.truncatedSum f N - Balanced975Reduction.divisorSum f N) /
        ((N : ℝ) * log (N : ℝ))) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := truncatedSum_divisorSum_fixed_prefix f hpos
  apply ((Balanced975Reduction.fixed_prefix_vanishes K).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [hK] with N hN
  dsimp
  rw [hN]

/-- Transfer from the honest small-sum and root-bound inputs. Unlike the
higher-degree reduction, the quadratic conclusion has no residual term. -/
theorem quadratic_source_limit_of_small_asymptotic (f : ℤ[X])
    (hd : f.natDegree = 2) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A C : ℝ)
    (hsmall : Balanced975Reduction.SmallDivisorAsymptotic f A)
    (hR : ∀ᶠ Y : ℕ in atTop, Root975Transfer.rootSum f Y ≤ C * Y) :
    Tendsto (fun x : ℝ ↦ Balanced975Reduction.Erdos975Sum f x / (x * log x))
      atTop (𝓝 (2 * A)) := by
  have hnat : Tendsto (fun N : ℕ ↦
      Balanced975Reduction.truncatedSum f N / ((N : ℝ) * log (N : ℝ)))
        atTop (𝓝 (2 * A)) := by
    have h := ((hsmall.const_mul 2).add
      (quadratic_divisor_error_tendsto_zero f hd hpos C hR)).add
        (truncation_error_tendsto_zero f hpos)
    simp only [add_zero] at h
    apply h.congr
    intro N
    ring
  simpa only [Balanced975Reduction.source_sum_exact] using
    (Balanced975Reduction.real_limit_iff_natural_limit
      (Balanced975Reduction.truncatedSum f) (2 * A)).mpr hnat

/-- Complete quadratic transfer from `R(Y) = O(Y)` and
`H(Y) / log Y → A`, with the original real-variable sum and normalization.
The hypotheses tolerate finitely many integer roots or negative values. -/
theorem quadratic_source_limit_of_root_bounds (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A C : ℝ)
    (hR : ∀ᶠ Y : ℕ in atTop, Root975Transfer.rootSum f Y ≤ C * Y)
    (hH : Root975Transfer.RootHarmonicAsymptotic f A) :
    Tendsto (fun x : ℝ ↦ Balanced975Reduction.Erdos975Sum f x / (x * log x))
      atTop (𝓝 (2 * A)) := by
  have hnz : ∀ᶠ n : ℕ in atTop, f.eval (n : ℤ) ≠ 0 := by
    filter_upwards [(Balanced975Reduction.positivity_iff_natural f).mp hpos] with n hn
    omega
  exact quadratic_source_limit_of_small_asymptotic f hd hpos A C
    (Root975Transfer.smallDivisorAsymptotic_of_eventual_root_bounds f A C hnz hR hH) hR

/-- The same transfer with Mathlib's literal big-O predicate for `R`. -/
theorem quadratic_source_limit_of_root_bigO (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A : ℝ)
    (hR : Root975Transfer.rootSum f =O[atTop] (fun Y : ℕ ↦ (Y : ℝ)))
    (hH : Root975Transfer.RootHarmonicAsymptotic f A) :
    Tendsto (fun x : ℝ ↦ Balanced975Reduction.Erdos975Sum f x / (x * log x))
      atTop (𝓝 (2 * A)) := by
  obtain ⟨C, hC⟩ := hR.bound
  apply quadratic_source_limit_of_root_bounds f hd hpos A C _ hH
  filter_upwards [hC] with Y hY
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (Root975Transfer.rootSum_nonneg f Y), abs_of_nonneg (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]
      using hY

/-- A mean root count alone supplies both arithmetic hypotheses. No
irreducibility assumption is needed for this conditional implication. -/
theorem quadratic_source_limit_of_meanRootCount (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A : ℝ)
    (hmean : Root975Transfer.MeanRootCount f A) :
    Tendsto (fun x : ℝ ↦ Balanced975Reduction.Erdos975Sum f x / (x * log x))
      atTop (𝓝 (2 * A)) := by
  obtain ⟨C, _, hC⟩ := Root975Transfer.rootSum_bound_of_meanRootCount f A hmean
  exact quadratic_source_limit_of_root_bounds f hd hpos A C (Eventually.of_forall hC)
    (Root975Transfer.rootHarmonicAsymptotic_of_meanRootCount f A hmean)

open scoped ArithmeticFunction.sigma

/-- The requested positive-limit statement, spelling out the source sum
literally. Positivity of the arithmetic constant is an explicit input. -/
theorem completeQuadraticTransfer (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A C : ℝ) (hA : 0 < A)
    (hR : ∀ᶠ Y : ℕ in atTop, Root975Transfer.rootSum f Y ≤ C * Y)
    (hH : Root975Transfer.RootHarmonicAsymptotic f A) :
    0 < 2 * A ∧ Tendsto
      (fun x : ℝ ↦ (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * log x))
        atTop (𝓝 (2 * A)) :=
  ⟨by positivity, quadratic_source_limit_of_root_bounds f hd hpos A C hR hH⟩

/-- Erdős 975 in degree two, conditional only on a positive mean root count.
This is not an assertion that such a root mean is known for every input. -/
theorem erdos975_quadratic_of_meanRootCount (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A : ℝ) (hA : 0 < A)
    (hmean : Root975Transfer.MeanRootCount f A) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x : ℝ ↦ (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * log x))
        atTop (𝓝 c) :=
  ⟨2 * A, by positivity, quadratic_source_limit_of_meanRootCount f hd hpos A hmean⟩

end Quadratic975Transfer
