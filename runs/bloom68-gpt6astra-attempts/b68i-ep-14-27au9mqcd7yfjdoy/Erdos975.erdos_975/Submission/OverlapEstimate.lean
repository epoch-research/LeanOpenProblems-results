import Submission.GeneralRootMean
import Submission.PolynomialGrowth
import Submission.LinearCase

/-!
# Negligibility of the overlap of small divisor pairs

For an eventually positive irreducible integer polynomial of degree at least two,
`overlapSum (fun n => (f.eval (n : ℤ)).toNat) N / (N * log N)` tends to zero.

The finite estimate splits inputs at `M` and divisors at `D`. With
`M = N / k` and `D = N / (2 * k ^ 2)`, quadratic lower growth excludes overlap
divisors at most `D` for inputs greater than `M`. Exact polynomial congruence
counting then bounds the overlap by
`M * H(N) + N * (H(N) - H(D)) + 2 * R(N)`.
For each fixed positive `k`, the normalized bound tends to `κ / k`.
Letting `k` grow proves the result from the ordinary root mean, supplied
unconditionally by `GeneralRootMean`.

All finite upper bounds permit nonpositive values in the initial segment.
This module does not import `Submission.Spec`, assume an Erdős divisor bound,
or assert a balanced-divisor asymptotic.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace Erdos975.OverlapEstimate

open PolynomialCongruences

/-- Forgetting the quotient condition only increases the overlap count. -/
theorem overlapCount_le_smallCount (m N : ℕ) :
    DivisorReduction.overlapCount m N ≤ DivisorReduction.smallCount m N := by
  apply Finset.card_le_card
  intro d hd
  simp only [Finset.mem_filter] at hd ⊢
  exact ⟨hd.1, hd.2.1⟩

/-- If the value exceeds `N * D`, every overlap divisor lies above `D`. -/
theorem overlapCount_le_bandCount (m D N : ℕ) (hm : N * D < m) :
    DivisorReduction.overlapCount m N ≤ DivisorReduction.bandCount m D N := by
  apply Finset.card_le_card
  intro d hd
  simp only [Finset.mem_filter] at hd ⊢
  refine ⟨hd.1, ?_, hd.2.1⟩
  by_contra h
  have hp := Nat.mul_le_mul (Nat.le_of_not_gt h) hd.2.2
  have heq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd.1)
  nlinarith

/-- Splitting the input interval and discarding restrictions gives a small-input
sum plus a divisor-band sum. No positivity of the sequence is required. -/
theorem overlapSum_le_small_add_band (a : ℕ → ℕ) (M D N : ℕ) (hM : M ≤ N)
    (hlarge : ∀ n ∈ Icc 1 N, M < n → N * D < a n) :
    DivisorReduction.overlapSum a N ≤
      (∑ n ∈ Icc 1 M, (DivisorReduction.smallCount (a n) N : ℝ)) +
        ∑ n ∈ Icc 1 N, (DivisorReduction.bandCount (a n) D N : ℝ) := by
  have hfilter : (Icc 1 N).filter (fun n => n ≤ M) = Icc 1 M := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hs : (∑ n ∈ Icc 1 N,
      if n ≤ M then (DivisorReduction.smallCount (a n) N : ℝ) else 0) =
      ∑ n ∈ Icc 1 M, (DivisorReduction.smallCount (a n) N : ℝ) := by
    rw [← Finset.sum_filter, hfilter]
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hnm : n ≤ M
  · rw [if_pos hnm]
    have h : (DivisorReduction.overlapCount (a n) N : ℝ) ≤
        DivisorReduction.smallCount (a n) N := by
      exact_mod_cast overlapCount_le_smallCount (a n) N
    exact h.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · rw [if_neg hnm, zero_add]
    exact_mod_cast overlapCount_le_bandCount (a n) D N (hlarge n hn (by omega))

/-- The small-divisor upper estimate needs no positivity, even in the prefix. -/
theorem smallDivisorSum_le (f : Polynomial ℤ) (M N : ℕ) :
    smallDivisorSum f M N ≤ (M : ℝ) * harmonicRootSum f N + rootSum f N := by
  have hsmall : smallDivisorSum f M N ≤ congruenceSum f M N := by
    rw [congruenceSum_eq_sum_value_counts]
    apply Finset.sum_le_sum
    intro n _
    exact_mod_cast smallCount_le_congruenceCount (f.eval (n : ℤ)) N
  have h := (abs_le.mp (congruenceSum_sub_le f M N)).2
  linarith

/-- On any divisor band, taking `toNat` can only lose integer congruences. -/
theorem bandCount_le_congruenceCount (z : ℤ) (D N : ℕ) :
    DivisorReduction.bandCount z.toNat D N ≤
      ((Ioc D N).filter fun q : ℕ => (q : ℤ) ∣ z).card := by
  by_cases hz : 0 < z
  · apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
    exact ⟨hq.2, (dvd_toNat_iff z q hz.le).mp (Nat.dvd_of_mem_divisors hq.1)⟩
  · have hz' : z.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hz)
    simp [hz', DivisorReduction.bandCount]

/-- Double counting integer congruences on a fixed divisor band. -/
theorem sum_bandCount_le_congruenceSum (f : Polynomial ℤ) (D N : ℕ) :
    (∑ n ∈ Icc 1 N, (DivisorReduction.bandCount (f.eval (n : ℤ)).toNat D N : ℝ)) ≤
      ∑ q ∈ Ioc D N,
        (((Icc 1 N).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) := by
  have hcomm : (∑ n ∈ Icc 1 N,
      ((Ioc D N).filter fun q : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card) =
      ∑ q ∈ Ioc D N,
        ((Icc 1 N).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hsum := Finset.sum_le_sum (fun n (_ : n ∈ Icc 1 N) =>
    bandCount_le_congruenceCount (f.eval (n : ℤ)) D N)
  rw [hcomm] at hsum
  exact_mod_cast hsum

/-- The fixed-band sum costs its harmonic main term and at most one root sum. -/
theorem sum_bandCount_le (f : Polynomial ℤ) (D N : ℕ) (hD : D ≤ N) :
    (∑ n ∈ Icc 1 N, (DivisorReduction.bandCount (f.eval (n : ℤ)).toNat D N : ℝ)) ≤
      (N : ℝ) * (harmonicRootSum f N - harmonicRootSum f D) + rootSum f N := by
  have hsub : Icc 1 D ⊆ Icc 1 N := Finset.Icc_subset_Icc le_rfl hD
  have hdiff : Icc 1 N \ Icc 1 D = Ioc D N := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hH : (∑ q ∈ Ioc D N, (rootCount f q : ℝ) / q) =
      harmonicRootSum f N - harmonicRootSum f D := by
    have h := Finset.sum_sdiff (f := fun q => (rootCount f q : ℝ) / q) hsub
    rw [hdiff] at h
    unfold harmonicRootSum
    linarith
  have hR : (∑ q ∈ Ioc D N, (rootCount f q : ℝ)) ≤ rootSum f N := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
      omega
    · intro q _ _
      positivity
  calc
    _ ≤ ∑ q ∈ Ioc D N,
        (((Icc 1 N).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) :=
      sum_bandCount_le_congruenceSum f D N
    _ ≤ ∑ q ∈ Ioc D N, ((N : ℝ) * rootCount f q / q + rootCount f q) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le D) (Finset.mem_Ioc.mp hq).1
      have h := (abs_le.mp (count_Icc_one_sub_le f q N hqpos)).2
      linarith
    _ = (N : ℝ) * (∑ q ∈ Ioc D N, (rootCount f q : ℝ) / q) +
        ∑ q ∈ Ioc D N, (rootCount f q : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_div_assoc]
    _ ≤ (N : ℝ) * (harmonicRootSum f N - harmonicRootSum f D) + rootSum f N := by
      rw [hH]
      exact add_le_add le_rfl hR

/-- The finite overlap estimate. Its only growth assumption is on the input tail;
negative or zero polynomial values elsewhere are harmless for this upper bound. -/
theorem overlapSum_le_root_sums (f : Polynomial ℤ) (M D N : ℕ)
    (hM : M ≤ N) (hD : D ≤ N)
    (hlarge : ∀ n ∈ Icc 1 N, M < n → N * D < (f.eval (n : ℤ)).toNat) :
    DivisorReduction.overlapSum (fun n => (f.eval (n : ℤ)).toNat) N ≤
      (M : ℝ) * harmonicRootSum f N +
        (N : ℝ) * (harmonicRootSum f N - harmonicRootSum f D) + 2 * rootSum f N := by
  calc
    _ ≤ smallDivisorSum f M N +
        ∑ n ∈ Icc 1 N, (DivisorReduction.bandCount (f.eval (n : ℤ)).toNat D N : ℝ) :=
      overlapSum_le_small_add_band _ M D N hM hlarge
    _ ≤ ((M : ℝ) * harmonicRootSum f N + rootSum f N) +
        ((N : ℝ) * (harmonicRootSum f N - harmonicRootSum f D) + rootSum f N) :=
      add_le_add (smallDivisorSum_le f M N) (sum_bandCount_le f D N hD)
    _ = _ := by ring

/-- The integer cutoffs `N / k` and `N / (2*k²)` are compatible with quadratic
lower growth. All rounding is handled in natural-number arithmetic. -/
theorem cutoff_mul_lt_of_sq_le (m n N k : ℕ) (hk : 0 < k)
    (hn : N / k < n) (hgrowth : n ^ 2 ≤ 2 * m) :
    N * (N / (2 * k ^ 2)) < m := by
  have hkn : N < k * n := by
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hk).mp hn
  have hk2 : 0 < 2 * k ^ 2 := by positivity
  apply (Nat.mul_lt_mul_left hk2).mp
  calc
    (2 * k ^ 2) * (N * (N / (2 * k ^ 2))) = N * ((2 * k ^ 2) * (N / (2 * k ^ 2))) := by
      ring
    _ ≤ N * N := Nat.mul_le_mul_left N (Nat.mul_div_le N (2 * k ^ 2))
    _ < (k * n) * (k * n) := Nat.mul_self_lt_mul_self hkn
    _ = k ^ 2 * n ^ 2 := by ring
    _ ≤ k ^ 2 * (2 * m) := Nat.mul_le_mul_left (k ^ 2) hgrowth
    _ = (2 * k ^ 2) * m := by ring

/-- At every fixed positive scale, eventual quadratic growth supplies the finite
root-sum upper bound for all sufficiently large endpoints. -/
theorem eventually_overlapSum_le_root_sums (f : Polynomial ℤ) (k : ℕ) (hk : 0 < k)
    (hgrowth : ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ 2 * (f.eval (n : ℤ)).toNat) :
    ∀ᶠ N : ℕ in atTop,
      DivisorReduction.overlapSum (fun n => (f.eval (n : ℤ)).toNat) N ≤
        ((N / k : ℕ) : ℝ) * harmonicRootSum f N +
          (N : ℝ) * (harmonicRootSum f N - harmonicRootSum f (N / (2 * k ^ 2))) +
            2 * rootSum f N := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hgrowth
  filter_upwards [(Nat.tendsto_div_const_atTop hk.ne').eventually_ge_atTop n₀] with N hN
  apply overlapSum_le_root_sums f (N / k) (N / (2 * k ^ 2)) N
    (Nat.div_le_self N k) (Nat.div_le_self N (2 * k ^ 2))
  intro n _ hn
  exact cutoff_mul_lt_of_sq_le _ n N k hk hn (hn₀ n (by omega))

/-- A fixed positive integer rescaling of the harmonic cutoff preserves its
leading logarithmic mean. -/
theorem harmonicRootSum_div_const_tendsto (f : Polynomial ℤ) (κ : ℝ) (d : ℕ)
    (hd : 0 < d)
    (hharmonic : Tendsto (fun N : ℕ => harmonicRootSum f N / Real.log (N : ℝ))
      atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ => harmonicRootSum f (N / d) / Real.log (N : ℝ))
      atTop (𝓝 κ) := by
  have hdiv := Nat.tendsto_div_const_atTop hd.ne'
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog := LinearCase.tendsto_log_div_log tendsto_natCast_atTop_atTop
    (PolynomialRootMean.tendsto_nat_div_div d) (inv_pos.mpr hdreal)
  have h := (hharmonic.comp hdiv).mul hlog
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [hdiv.eventually_ge_atTop (2 : ℕ)] with N hN
  have hlogD : Real.log ((N / d : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < N / d by omega))).ne'
  exact div_mul_div_cancel₀ hlogD

/-- The normalized fixed-scale majorant, written as products and differences
whose limits follow directly from the ordinary and harmonic root means. -/
def fixedScaleBound (f : Polynomial ℤ) (k N : ℕ) : ℝ :=
  (((N / k : ℕ) : ℝ) / (N : ℝ)) * (harmonicRootSum f N / Real.log (N : ℝ)) +
    (harmonicRootSum f N / Real.log (N : ℝ) -
      harmonicRootSum f (N / (2 * k ^ 2)) / Real.log (N : ℝ)) +
    2 * ((rootSum f N / (N : ℝ)) / Real.log (N : ℝ))

/-- For fixed `k > 0`, the upper majorant has limit `κ / k`, not just a bounded
limsup. The root-count error vanishes using its ordinary mean directly. -/
theorem fixedScaleBound_tendsto (f : Polynomial ℤ) (κ : ℝ) (k : ℕ) (hk : 0 < k)
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fixedScaleBound f k) atTop (𝓝 (κ / (k : ℝ))) := by
  have hH := RootMean.harmonicRootSum_tendsto_of_rootMean f κ hmean
  have hD := harmonicRootSum_div_const_tendsto f κ (2 * k ^ 2) (by positivity) hH
  have hR := hmean.div_atTop RootMean.tendsto_log_nat_atTop
  have h := (((PolynomialRootMean.tendsto_nat_div_div k).mul hH).add (hH.sub hD)).add
    (hR.const_mul 2)
  have hc : (k : ℝ)⁻¹ * κ + (κ - κ) + 2 * 0 = κ / (k : ℝ) := by ring
  rw [hc] at h
  exact h

/-- Quadratic lower growth makes the normalized overlap eventually bounded by
each of the fixed-scale majorants. -/
theorem eventually_overlapSum_normalized_le (f : Polynomial ℤ) (k : ℕ) (hk : 0 < k)
    (hgrowth : ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ 2 * (f.eval (n : ℤ)).toNat) :
    ∀ᶠ N : ℕ in atTop,
      DivisorReduction.overlapSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ)) ≤ fixedScaleBound f k N := by
  filter_upwards [eventually_overlapSum_le_root_sums f k hk hgrowth,
    eventually_ge_atTop (2 : ℕ)] with N hbound hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  calc
    _ ≤ (((N / k : ℕ) : ℝ) * harmonicRootSum f N +
          (N : ℝ) * (harmonicRootSum f N - harmonicRootSum f (N / (2 * k ^ 2))) +
            2 * rootSum f N) / ((N : ℝ) * Real.log (N : ℝ)) :=
      div_le_div_of_nonneg_right hbound (mul_pos hNpos hlogpos).le
    _ = fixedScaleBound f k N := by
      unfold fixedScaleBound
      field_simp [hNpos.ne', hlogpos.ne']

/-- The analytic overlap theorem needs only quadratic lower growth and an
ordinary root mean. No weighted-root bound or divisor-sum estimate is used. -/
theorem overlapSum_tendsto_zero_of_growth_and_rootMean (f : Polynomial ℤ) (κ : ℝ)
    (hgrowth : ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ 2 * (f.eval (n : ℤ)).toNat)
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.overlapSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    apply lt_of_lt_of_le hb
    apply div_nonneg
    · unfold DivisorReduction.overlapSum
      positivity
    · exact mul_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  · intro b hb
    have hvanish : Tendsto (fun k : ℕ => κ / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨k, hk, hκk⟩ :=
      ((eventually_gt_atTop (0 : ℕ)).and (hvanish.eventually_lt_const hb)).exists
    filter_upwards [eventually_overlapSum_normalized_le f k hk hgrowth,
      (fixedScaleBound_tendsto f κ k hk hmean).eventually_lt_const hκk] with N hN hNk
    exact hN.trans_lt hNk

/-- Conditional on the ordinary root mean, every eventually positive polynomial
of degree at least two has negligible overlap. -/
theorem overlapSum_tendsto_zero_of_rootMean (f : Polynomial ℤ) (κ : ℝ)
    (hd : 2 ≤ f.natDegree) (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ))
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.overlapSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) :=
  overlapSum_tendsto_zero_of_growth_and_rootMean f κ
    (PolynomialGrowth.eventually_sq_le_twice_toNat f hd hpos) hmean

/-- **Unconditional overlap estimate in every degree at least two.**
Irreducibility supplies the ordinary root mean, and eventual positivity supplies
quadratic lower growth. There are no additional analytic hypotheses. -/
theorem overlapSum_tendsto_zero (f : Polynomial ℤ) (hf : Irreducible f)
    (hd : 2 ≤ f.natDegree) (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ)) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.overlapSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) := by
  obtain ⟨κ, _, hmean⟩ :=
    PolynomialRootMean.exists_pos_rootMean_of_irreducible f hf (by omega)
  exact overlapSum_tendsto_zero_of_rootMean f κ hd hpos hmean

/-- The same conclusion with eventual positivity on integer inputs, in the
`1 ≤ f.eval n` form used by the original problem statement. -/
theorem overlapSum_tendsto_zero_of_eventually_pos_int (f : Polynomial ℤ)
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.overlapSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) := by
  apply overlapSum_tendsto_zero f hf hd
  have hposnat : ∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℤ)) atTop atTop).eventually hpos
  exact hposnat.mono fun _ hn => by omega

end Erdos975.OverlapEstimate
