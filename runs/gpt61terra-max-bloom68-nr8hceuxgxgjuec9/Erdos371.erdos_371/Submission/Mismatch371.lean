import Submission.Truncated371

/-!
# A weighted mismatch inequality for actual prime-factor comparisons

A fixed primorial cutoff gives a periodic comparison predictor.  This file
proves a finite inequality relating its mistakes to the normalized logarithmic
increments of `Nat.maxPrimeFac`.  It also gives a conditional lower-bound
principle.  No asymptotic equidistribution or positive gap estimate is
asserted here, and no form of the specification is imported.
-/

open Filter Finset
open scoped BigOperators Topology

noncomputable section

namespace Erdos371Mismatch

/-- The sign convention used for real increments.  A zero increment has
value `-1`; its contribution to the weighted formula is nevertheless zero. -/
def incrementSign (x : ℝ) : ℝ := if 0 < x then 1 else -1

/-- The exact amount of logarithmic gap carried by a wrong ±1 predictor. -/
lemma weighted_point_identity (x s : ℝ) (hs : s = 1 ∨ s = -1) :
    (|x| - s * x) / 2 = if s ≠ incrementSign x then |x| else 0 := by
  rcases hs with rfl | rfl
  · by_cases hx : 0 < x
    · norm_num [incrementSign, hx, abs_of_pos hx]
    · have hx' : x ≤ 0 := le_of_not_gt hx
      norm_num [incrementSign, hx, abs_of_nonpos hx']; ring
  · by_cases hx : 0 < x
    · norm_num [incrementSign, hx, abs_of_pos hx]
    · have hx' : x ≤ 0 := le_of_not_gt hx
      norm_num [incrementSign, hx, abs_of_nonpos hx']

/-- For a gap of magnitude at most one, its wrong-prediction weight is at
most one. -/
lemma weighted_point_le_mismatch (x s : ℝ) (hs : s = 1 ∨ s = -1)
    (hx : |x| ≤ 1) :
    (|x| - s * x) / 2 ≤ if s ≠ incrementSign x then 1 else 0 := by
  rw [weighted_point_identity x s hs]
  split_ifs <;> simp_all

/-- The logarithmic change of the actual greatest prime factor on the
comparison from `n` to `n+1`, scaled by `log N`. -/
def logGap (N n : ℕ) : ℝ :=
  (Real.log (Nat.maxPrimeFac (n + 1) : ℝ) -
    Real.log (Nat.maxPrimeFac n : ℝ)) / Real.log N

lemma one_le_maxPrimeFac {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Nat.maxPrimeFac n := by
  rcases eq_or_lt_of_le hn with heq | hlt
  · subst n
    simp
  · exact (Nat.prime_maxPrimeFac_of_one_lt n hlt).one_lt.le

lemma logGap_zero (N : ℕ) : logGap N 0 = 0 := by
  simp [logGap]

/-- For positive `n` and `N ≥ 2`, the sign of the logarithmic increment is
exactly the sign of the original prime-factor comparison. -/
lemma logGap_pos_iff {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    0 < logGap N n ↔ Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hp : 0 < (Nat.maxPrimeFac n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_maxPrimeFac hn))
  have hq : 0 < (Nat.maxPrimeFac (n + 1) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_maxPrimeFac (by omega)))
  unfold logGap
  rw [div_pos_iff_of_pos_right hlog, sub_pos, Real.log_lt_log_iff hp hq]
  exact_mod_cast Iff.rfl

/-- On `[1,N)`, each normalized logarithmic gap has absolute value at most 1. -/
lemma logGap_abs_le_one {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (hnN : n < N) :
    |logGap N n| ≤ 1 := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hp1 : (1 : ℝ) ≤ (Nat.maxPrimeFac n : ℝ) := by exact_mod_cast one_le_maxPrimeFac hn
  have hq1 : (1 : ℝ) ≤ (Nat.maxPrimeFac (n + 1) : ℝ) := by
    exact_mod_cast one_le_maxPrimeFac (show 1 ≤ n + 1 by omega)
  have hpN : (Nat.maxPrimeFac n : ℝ) ≤ N := by
    exact_mod_cast (Nat.maxPrimeFac_le.trans (show n ≤ N by omega))
  have hqN : (Nat.maxPrimeFac (n + 1) : ℝ) ≤ N := by
    exact_mod_cast (Nat.maxPrimeFac_le.trans (show n + 1 ≤ N by omega))
  have hlp0 : 0 ≤ Real.log (Nat.maxPrimeFac n : ℝ) := Real.log_nonneg hp1
  have hlq0 : 0 ≤ Real.log (Nat.maxPrimeFac (n + 1) : ℝ) := Real.log_nonneg hq1
  have hlpN : Real.log (Nat.maxPrimeFac n : ℝ) ≤ Real.log N :=
    Real.log_le_log (by positivity) hpN
  have hlqN : Real.log (Nat.maxPrimeFac (n + 1) : ℝ) ≤ Real.log N :=
    Real.log_le_log (by positivity) hqN
  unfold logGap
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hlog]
    linarith
  · rw [div_le_iff₀ hlog]
    linarith

lemma proxy_sign_cases (B n : ℕ) :
    (Erdos371Truncated.sign B n : ℝ) = 1 ∨ (Erdos371Truncated.sign B n : ℝ) = -1 := by
  unfold Erdos371Truncated.sign
  split_ifs <;> norm_num

lemma actual_sign_eq_incrementSign {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    (Erdos371Truncated.actualSign n : ℝ) = incrementSign (logGap N n) := by
  unfold Erdos371Truncated.actualSign incrementSign
  simp only [logGap_pos_iff hN hn]
  split_ifs <;> norm_num

/-- The number of wrong predictions of the actual prime-factor comparison. -/
def predictionErrorCount (s : ℕ → ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => Erdos371Truncated.actualSign n ≠ s n).card

/-- For every ±1 predictor, the total wrong-prediction weight of the
normalized log gaps is bounded by the number of actual sign mismatches.
The index zero has zero log gap. -/
theorem general_log_gap_mismatch_bound (s : ℕ → ℤ) (N : ℕ) (hN : 2 ≤ N)
    (hs : ∀ n, (s n : ℝ) = 1 ∨ (s n : ℝ) = -1) :
    (∑ n ∈ Finset.range N, (|logGap N n| - (s n : ℝ) * logGap N n) / 2) ≤
        (predictionErrorCount s N : ℝ) := by
  have hp (n : ℕ) (hn : n < N) :
      (|logGap N n| - (s n : ℝ) * logGap N n) / 2 ≤
        if Erdos371Truncated.actualSign n ≠ s n then (1 : ℝ) else 0 := by
    by_cases hz : n = 0
    · subst n
      simp only [logGap_zero, abs_zero, mul_zero, sub_self, zero_div]
      split_ifs <;> norm_num
    · have hn1 : 1 ≤ n := by omega
      have hi := weighted_point_le_mismatch (logGap N n) (s n : ℝ)
        (hs n) (logGap_abs_le_one hN hn1 hn)
      rw [← actual_sign_eq_incrementSign hN hn1] at hi
      have he : ((s n : ℝ) ≠ (Erdos371Truncated.actualSign n : ℝ)) ↔
          Erdos371Truncated.actualSign n ≠ s n := by
        constructor
        · intro h heq
          apply h
          exact_mod_cast heq.symm
        · intro h heq
          apply h
          exact_mod_cast heq.symm
      simpa only [he] using hi
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        if Erdos371Truncated.actualSign n ≠ s n then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro n hn
          exact hp n (Finset.mem_range.mp hn)
    _ = (predictionErrorCount s N : ℝ) := by
      rw [Finset.sum_boole]
      rfl

/-- The finite inequality specialized to the cutoff-prime predictor. -/
theorem log_gap_mismatch_bound (B N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Finset.range N,
      (|logGap N n| - (Erdos371Truncated.sign B n : ℝ) * logGap N n) / 2) ≤
        (Erdos371Truncated.signMismatchCount B N : ℝ) := by
  simpa [predictionErrorCount, Erdos371Truncated.signMismatchCount] using
    general_log_gap_mismatch_bound (Erdos371Truncated.sign B) N hN (proxy_sign_cases B)

/-- The normalized mean absolute gap of the actual factors. -/
def meanAbsGap (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, |logGap N n|) / N

/-- The normalized correlation of proxy sign and actual logarithmic gap. -/
def meanProxyGapCorrelation (B N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, (Erdos371Truncated.sign B n : ℝ) * logGap N n) / N

/-- The proportion of indices with actual/proxy sign disagreement. -/
def mismatchProportion (B N : ℕ) : ℝ :=
  (Erdos371Truncated.signMismatchCount B N : ℝ) / N

/-- A normalized form of the finite mismatch bound. -/
theorem mean_gap_le_twice_mismatch_add_correlation (B N : ℕ) (hN : 2 ≤ N) :
    meanAbsGap N ≤ 2 * mismatchProportion B N + meanProxyGapCorrelation B N := by
  have h := log_gap_mismatch_bound B N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [← Finset.sum_div, Finset.sum_sub_distrib] at h
  unfold meanAbsGap mismatchProportion meanProxyGapCorrelation
  apply (div_le_iff₀ hn).2
  have hh : (∑ n ∈ Finset.range N, |logGap N n|) ≤
      2 * (Erdos371Truncated.signMismatchCount B N : ℝ) +
        ∑ n ∈ Finset.range N, (Erdos371Truncated.sign B n : ℝ) * logGap N n := by
    linarith
  field_simp
  linarith

/-- If the mean absolute gap has a positive eventual lower bound while the
proxy-gap correlation tends to zero, the mismatch proportion has a positive
eventual lower bound.  Both analytic inputs are explicit assumptions. -/
theorem eventual_mismatch_lower_of_gap (B : ℕ) (c ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ᶠ N : ℕ in atTop, c ≤ meanAbsGap N)
    (hcorr : Tendsto (meanProxyGapCorrelation B) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, (c - ε) / 2 ≤ mismatchProportion B N := by
  have hevent : ∀ᶠ N : ℕ in atTop, meanProxyGapCorrelation B N < ε :=
    hcorr.eventually (eventually_lt_nhds hε)
  filter_upwards [hgap, hevent, eventually_ge_atTop (2 : ℕ)] with N hg hc hN
  have hfinite := mean_gap_le_twice_mismatch_add_correlation B N hN
  linarith

end Erdos371Mismatch

#print axioms Erdos371Mismatch.weighted_point_identity
#print axioms Erdos371Mismatch.general_log_gap_mismatch_bound
#print axioms Erdos371Mismatch.log_gap_mismatch_bound
#print axioms Erdos371Mismatch.mean_gap_le_twice_mismatch_add_correlation
#print axioms Erdos371Mismatch.eventual_mismatch_lower_of_gap
