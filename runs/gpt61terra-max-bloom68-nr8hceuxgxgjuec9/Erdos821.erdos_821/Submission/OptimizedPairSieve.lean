import Submission.QuantitativeFixedPower

/-!
# Optimized pair sieve and fixed-power inverse-totient bounds

The pair-sieve level can be any fixed power `X^a` with `0 < a < 1/2`.
Its error is eventually at most `sqrt X`, and the mass is at most
`m * X/k` for any fixed `m > 1`, uniformly for `0 < k ≤ X^(1/4)`.
Consequently the Selberg bound holds with constant `16*m/a^2`.  In
particular `a = 49/100`, `m = 51/50` give constant 68.  Allowing `a` and
`m` to approach their endpoints yields every constant greater than 64.
These are fixed-power partial results, not the full Erdős 821 conjecture.
-/

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
open Finset Nat ArithmeticFunction Filter
open Erdos821.PairSieve Erdos821.QuantDenom Erdos821.PrimePairBridge
open Erdos821.QuantitativePigeonhole Erdos821.QuantitativeFixedPower

namespace Erdos821.OptimizedPairSieve

/-- The full error, including the small-prime exception, is eventually
at most `sqrt X` at every fixed sieve level below `X^(1/2)`. -/
theorem eventually_pair_sieve_error_small_of_level (a : ℝ)
    (ha : 0 < a) (ha_half : a < 1 / 2) :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ a * (1 + Real.log ((X : ℝ) ^ a)) ^ 6 +
        (X : ℝ) ^ a ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
  let r : ℝ := (1 / 2 - a) / 6
  have hr : 0 < r := by dsimp [r]; linarith
  have hlog := eventually_log_le_power r (1 / 4) hr (by norm_num)
  have hpow : ∀ᶠ X : ℕ in atTop, (4 : ℝ) ≤ (X : ℝ) ^ r := by
    have ht := (_root_.tendsto_rpow_atTop hr).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact ht.eventually_ge_atTop 4
  filter_upwards [hlog, hpow, eventually_ge_atTop (2 : ℕ)] with X hlogX hpowX hX
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  let y : ℝ := (X : ℝ) ^ a
  let z : ℝ := (X : ℝ) ^ r
  let H : ℝ := 1 + Real.log y
  have hy1 : 1 ≤ y := Real.one_le_rpow hxone ha.le
  have hy0 : 0 ≤ y := by linarith
  have hlogy : Real.log y = a * Real.log X := by
    dsimp [y]
    rw [Real.log_rpow hxpos]
  have hH1 : 1 ≤ H := by
    dsimp [H]
    linarith [Real.log_nonneg hy1]
  have hHle : H ≤ z / 2 := by
    have haux : 0 ≤ (1 - a) * Real.log X :=
      mul_nonneg (by linarith) (Real.log_nonneg hxone)
    change Real.log X ≤ (1 / 4 : ℝ) * z at hlogX
    change (4 : ℝ) ≤ z at hpowX
    dsimp [H]
    rw [hlogy]
    nlinarith
  have hHpow1 : (1 : ℝ) ≤ H ^ 6 := one_le_pow₀ hH1
  have hHpow : H ^ 6 ≤ (z / 2) ^ 6 := pow_le_pow_left₀ (by linarith) hHle _
  have hprod : y * z ^ 6 = (X : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [y, z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
    congr 1
    dsimp [r]
    ring
  have herr1 : y * H ^ 6 + y ≤ 2 * y * H ^ 6 := by
    have hh : y ≤ y * H ^ 6 := le_mul_of_one_le_right hy0 hHpow1
    nlinarith
  have herr2 : 2 * y * H ^ 6 ≤ 2 * y * (z / 2) ^ 6 := by
    exact mul_le_mul_of_nonneg_left hHpow (by positivity)
  have herr3 : 2 * y * (z / 2) ^ 6 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hxpow : 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
    calc
      2 * y * (z / 2) ^ 6 = (1 / 32 : ℝ) * (y * z ^ 6) := by ring
      _ = (1 / 32 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by rw [hprod]
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
  exact herr1.trans (herr2.trans herr3)

/-- The sieve mass `floor(X/k)+1` is asymptotically at most `m X/k`,
uniformly for all positive `k ≤ X^(1/4)` and each fixed `m > 1`. -/
theorem eventually_pair_sieve_mass_bound (m : ℝ) (hm : 1 < m) :
    ∀ᶠ X : ℕ in atTop,
      ∀ k ∈ Finset.Ioc 0 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊,
        ((X / k + 1 : ℕ) : ℝ) ≤ m * (X : ℝ) / k := by
  have hm0 : 0 < m - 1 := by linarith
  have hlarge : ∀ᶠ X : ℕ in atTop,
      1 / (m - 1) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    have ht := (_root_.tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact ht.eventually_ge_atTop _
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ)] with X hlargeX hX
  intro k hk
  have hkpos : 0 < k := (Finset.mem_Ioc.mp hk).1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hkle : (k : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (k : ℝ) ≤ (⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.mp hk).2
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hprod : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) = X := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have hmulK : (k : ℝ) * (1 / (m - 1)) ≤ X := by
    calc
      (k : ℝ) * (1 / (m - 1)) ≤ k * (X : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hlargeX hkR.le
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hkle (Real.rpow_nonneg hxpos.le _)
      _ = X := hprod
  have hratio : 1 / (m - 1) ≤ (X : ℝ) / k := by
    apply (le_div_iff₀ hkR).2
    nlinarith [hmulK]
  have hratio' : 1 ≤ (m - 1) * ((X : ℝ) / k) := by
    have h := mul_le_mul_of_nonneg_left hratio hm0.le
    have hcancel : (m - 1) * (1 / (m - 1)) = 1 := by field_simp
    linarith
  have hQ : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) / k := Nat.cast_div_le
  rw [Nat.cast_add, Nat.cast_one]
  have hrew : m * (X : ℝ) / k = m * ((X : ℝ) / k) := by ring
  rw [hrew]
  nlinarith

/-- The error estimate at the concrete level `X^(49/100)`. -/
theorem eventually_pair_sieve_error_small_49_over_100 :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (49 / 100 : ℝ) *
        (1 + Real.log ((X : ℝ) ^ (49 / 100 : ℝ))) ^ 6 +
      (X : ℝ) ^ (49 / 100 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
  eventually_pair_sieve_error_small_of_level (49 / 100) (by norm_num) (by norm_num)

/-- The concrete uniform mass factor `51/50`. -/
theorem eventually_pair_sieve_mass_bound_51_over_50 :
    ∀ᶠ X : ℕ in atTop,
      ∀ k ∈ Finset.Ioc 0 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊,
        ((X / k + 1 : ℕ) : ℝ) ≤ (51 / 50 : ℝ) * (X : ℝ) / k :=
  eventually_pair_sieve_mass_bound (51 / 50) (by norm_num)

/-- Finite Selberg estimate at a variable power level, given an explicit
bound for the total mass. -/
theorem primePairs_even_upper_of_level (X k : ℕ) (a m : ℝ)
    (hX : 2 ≤ X) (hkpos : 0 < k) (ha : 0 < a) (hm : 1 < m)
    (hk : Even k) (hmass : ((X / k + 1 : ℕ) : ℝ) ≤ m * (X : ℝ) / k) :
    ((primePairs X k).card : ℝ) ≤
      ((m * 16 / a ^ 2) * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
      (X : ℝ) ^ a * (1 + Real.log ((X : ℝ) ^ a)) ^ 6 + (X : ℝ) ^ a := by
  let y : ℝ := (X : ℝ) ^ a
  let N : ℕ := X / k + 1
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hφ : (0 : ℝ) < k.totient := by exact_mod_cast (Nat.totient_pos.mpr hkpos)
  have hy : 1 ≤ y := Real.one_le_rpow hxone ha.le
  let s := pairSieve k N y hy hk
  let D : ℝ := ((k.totient : ℝ) / k) * (a * Real.log X) ^ 2 / 16
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hden : D ≤ s.selbergBoundingSum := by
    have h := selberg_denominator_log_lower s k (ne_of_gt hkpos) rfl
      (pairSieve_contains_level_primes k N y hy hk)
    change ((k.totient : ℝ) / k) * (Real.log y) ^ 2 / 16 ≤
      s.selbergBoundingSum at h
    have hlogy : Real.log y = a * Real.log X := by
      dsimp [y]
      rw [Real.log_rpow hxpos]
    simpa only [D, hlogy] using h
  have heq : (m * (X : ℝ) / k) / D =
      ((m * 16 / a ^ 2) * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by
    dsimp [D]
    field_simp [ne_of_gt hkR, ne_of_gt hφ, ne_of_gt ha, ne_of_gt hlog]
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      ((m * 16 / a ^ 2) * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by
    change (N : ℝ) / s.selbergBoundingSum ≤ _
    calc
      (N : ℝ) / s.selbergBoundingSum ≤ (m * X / k) / D :=
        div_le_div₀ (by positivity) hmass hDpos hden
      _ = _ := heq
  have hgen := s.selberg_bound_simple
  have herr := pairSieve_error_sum_le k N y hy hk
  have hpairs := primePairs_le_sifted_add X k hkpos y hy hk
  change ((primePairs X k).card : ℝ) ≤ s.siftedSum + y at hpairs
  change (∑ d ∈ s.prodPrimes.divisors,
      if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) ≤
      y * (1 + Real.log y) ^ 6 at herr
  change ((primePairs X k).card : ℝ) ≤ _ + y * (1 + Real.log y) ^ 6 + y
  linarith

/-- The uniform pair-sieve estimate with an arbitrary fixed level below
`sqrt X` and an arbitrary fixed mass inflation above 1. -/
theorem pairSieveBound_of_parameters (a m : ℝ)
    (ha : 0 < a) (ha_half : a < 1 / 2) (hm : 1 < m) :
    PairSieveBound (m * 16 / a ^ 2) := by
  filter_upwards [eventually_pair_sieve_error_small_of_level a ha ha_half,
    eventually_pair_sieve_mass_bound m hm, eventually_ge_atTop (2 : ℕ)]
    with X herr hmass hX
  intro k hk
  have hkpos : 0 < k := (Finset.mem_Ioc.mp hk).1
  rcases Nat.even_or_odd k with hkeven | hkodd
  · have h := primePairs_even_upper_of_level X k a m hX hkpos ha hm hkeven (hmass k hk)
    linarith
  · have hcard : ((primePairs X k).card : ℝ) ≤ 1 := by
      exact_mod_cast primePairs_odd_card_le_one X k hkpos hkodd
    have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hsqrt : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow hxone (by norm_num)
    have hmain : 0 ≤ ((m * 16 / a ^ 2) * X / (Real.log X) ^ 2) *
        (1 / (k.totient : ℝ)) := by positivity
    linarith

/-- Increasing the constant preserves the pair-sieve bound. -/
theorem pairSieveBound_mono {C D : ℝ} (hCD : C ≤ D) (hC : PairSieveBound C) :
    PairSieveBound D := by
  filter_upwards [hC] with X hX
  intro k hk
  have hfactor : 0 ≤ ((X : ℝ) / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by
    positivity
  have hcoeff : (C * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) ≤
      (D * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by
    calc
      (C * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) =
          C * (((X : ℝ) / (Real.log X) ^ 2) * (1 / (k.totient : ℝ))) := by ring
      _ ≤ D * (((X : ℝ) / (Real.log X) ^ 2) * (1 / (k.totient : ℝ))) :=
        mul_le_mul_of_nonneg_right hCD hfactor
      _ = (D * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by ring
  linarith [hX k hk]

/-- The requested concrete choice: `X^(49/100)` and mass factor `51/50`. -/
theorem pairSieveBound_68 : PairSieveBound 68 := by
  apply pairSieveBound_mono _
    (pairSieveBound_of_parameters (49 / 100) (51 / 50) (by norm_num)
      (by norm_num) (by norm_num))
  norm_num

/-- Every constant strictly larger than 64 is available: choose a level
exponent near `1/2` and a mass factor near `1`. -/
theorem pairSieveBound_of_gt_64 (C : ℝ) (hC : 64 < C) : PairSieveBound C := by
  let e : ℝ := (C - 64) / (8 * (C + 16))
  have he : 0 < e := by dsimp [e]; positivity
  have heSmall : e < 1 / 8 := by
    dsimp [e]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (C + 16))).2
    nlinarith
  let a : ℝ := 1 / 2 - e
  let m : ℝ := 1 + e
  have ha : 0 < a := by dsimp [a]; linarith
  have ha_half : a < 1 / 2 := by dsimp [a]; linarith
  have hm : 1 < m := by dsimp [m]; linarith
  have heq : e * (C + 16) = (C - 64) / 8 := by
    dsimp [e]
    field_simp
  have hcoef : m * 16 / a ^ 2 ≤ C := by
    apply (div_le_iff₀ (sq_pos_of_pos ha)).2
    dsimp [m, a]
    have hCe2 : 0 ≤ C * e ^ 2 := mul_nonneg (by linarith) (sq_nonneg e)
    nlinarith [heq, hCe2]
  exact pairSieveBound_mono hcoef (pairSieveBound_of_parameters a m ha ha_half hm)

/-- The logarithmic gap allowed by the limiting sieve constant is far below
`1/4`, as required by the prime-pair bridge. -/
theorem log_sieve_gap_lt_quarter : Real.log 2 / 6144 < 1 / 4 := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  nlinarith

/-- For any positive gap below `log(2)/6144`, one can choose a sieve
constant strictly greater than 64 within the exact smoothness budget. -/
theorem exists_sieve_constant_for_gap (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ < Real.log 2 / 6144) :
    ∃ C : ℝ, 64 < C ∧ 12 * C * δ ≤ Real.log 2 / 8 := by
  have hnum : 6144 * δ < Real.log 2 := by
    have h := (lt_div_iff₀ (show (0 : ℝ) < 6144 by norm_num)).mp hgap
    linarith
  have hupper : 64 < Real.log 2 / (96 * δ) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 96 * δ)).2
    nlinarith [hnum]
  let C : ℝ := (64 + Real.log 2 / (96 * δ)) / 2
  have hC : 64 < C := by dsimp [C]; linarith
  have hCupper : C < Real.log 2 / (96 * δ) := by dsimp [C]; linarith
  have hprod : C * (96 * δ) < Real.log 2 :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 96 * δ)).mp hCupper
  refine ⟨C, hC, ?_⟩
  nlinarith

/-- For each positive gap strictly below `log(2)/6144`, a positive
weighted proportion of shifted primes are `X^(1-δ)`-smooth eventually. -/
theorem eventually_smooth_weighted_lower_of_gap (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ < Real.log 2 / 6144) :
    ∀ᶠ X : ℕ in atTop,
      (Real.log 2 / 2) * X ≤
        ((Erdos821Necessary.smoothShiftedPrimes X
          ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) * Real.log X := by
  obtain ⟨C, hC, hbudget⟩ := exists_sieve_constant_for_gap δ hδ hgap
  have hsmall : δ ≤ 1 / 4 := le_of_lt (hgap.trans log_sieve_gap_lt_quarter)
  exact eventually_smooth_weighted_lower_of_pair_sieve C δ (by linarith) hδ hsmall
    hbudget (pairSieveBound_of_gt_64 C hC)

/-- At the concrete constant 68, the endpoint gap `log(2)/6528` itself
satisfies the budget and gives the weighted smooth-prime estimate. -/
theorem eventually_smooth_weighted_lower_68 :
    ∀ᶠ X : ℕ in atTop,
      (Real.log 2 / 2) * X ≤
        ((Erdos821Necessary.smoothShiftedPrimes X
          ⌊(X : ℝ) ^ (1 - Real.log 2 / 6528)⌋₊).card : ℝ) * Real.log X := by
  have hδpos : 0 < Real.log 2 / 6528 := by positivity
  have hδsmall : Real.log 2 / 6528 ≤ 1 / 4 := by
    have hlog : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h
      linarith
    nlinarith
  have hbudget : 12 * (68 : ℝ) * (Real.log 2 / 6528) ≤ Real.log 2 / 8 := by
    have heq : 12 * (68 : ℝ) * (Real.log 2 / 6528) = Real.log 2 / 8 := by ring
    exact heq.le
  exact eventually_smooth_weighted_lower_of_pair_sieve 68 (Real.log 2 / 6528)
    (by norm_num) hδpos hδsmall hbudget pairSieveBound_68

/-- Near-linear density for every smoothness gap below the limiting value. -/
theorem fixedThetaSmoothDensity_of_gap (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ < Real.log 2 / 6144) : FixedThetaSmoothDensity (1 - δ) := by
  apply fixed_theta_density_of_eventually_weighted _ (Real.log 2 / 2)
    (by have h := hgap.trans log_sieve_gap_lt_quarter; linarith) (by positivity)
  exact eventually_smooth_weighted_lower_of_gap δ hδ hgap

/-- The density theorem at the explicit constant 68 and its full budget. -/
theorem fixedThetaSmoothDensity_68 :
    FixedThetaSmoothDensity (1 - Real.log 2 / 6528) := by
  apply fixed_theta_density_of_eventually_weighted _ (Real.log 2 / 2)
    (by
      have hlog : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at h
        linarith
      nlinarith) (by positivity)
  exact eventually_smooth_weighted_lower_68

/-- The concrete `68` argument beats every exponent below `log(2)/6528`.
No endpoint is asserted. -/
theorem infinitely_many_g_gt_power_below_log_6528 (c : ℝ)
    (hc : c < Real.log 2 / 6528) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  have hδpos : 0 < Real.log 2 / 6528 := by positivity
  have hδsmall : Real.log 2 / 6528 < 1 := by
    have hlog : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h
      linarith
    nlinarith
  apply Erdos821.QuantitativePigeonhole.infinitely_many_g_gt_power_of_fixed_smooth_density
    (1 - Real.log 2 / 6528) c (by linarith) (by linarith) (by linarith)
  exact fixedThetaSmoothDensity_68

/-- Optimizing the fixed level and mass gives every exponent strictly below
`log(2)/6144`; nonpositive exponents are included.  The endpoint remains
unproved, and this is not the all-epsilon conjecture. -/
theorem infinitely_many_g_gt_power_below_log_6144 (c : ℝ)
    (hc : c < Real.log 2 / 6144) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  let B : ℝ := Real.log 2 / 6144
  let δ : ℝ := (max c 0 + B) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hmax : max c 0 < B := max_lt hc hB
  have hδpos : 0 < δ := by dsimp [δ]; linarith [le_max_right c 0]
  have hδgap : δ < Real.log 2 / 6144 := by dsimp [δ, B] at *; linarith
  have hcδ : c < δ := by dsimp [δ]; linarith [le_max_left c 0]
  have hδsmall : δ < 1 / 4 := hδgap.trans log_sieve_gap_lt_quarter
  apply Erdos821.QuantitativePigeonhole.infinitely_many_g_gt_power_of_fixed_smooth_density
    (1 - δ) c (by linarith) (by linarith) (by linarith)
  exact fixedThetaSmoothDensity_of_gap δ hδpos hδgap

/-- One explicit positive rational exponent below the optimized logarithmic
threshold. -/
theorem infinitely_many_g_gt_power_one_over_8864 :
    {n : ℕ | (n : ℝ) ^ (1 / (8864 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_below_log_6144
  have h := Real.log_two_gt_d9
  nlinarith

/-- Reformulation in the original epsilon notation, with a restricted range
of epsilon; the full conjecture is not claimed. -/
theorem original_superlevel_infinite_of_epsilon_gt_log_6144 (ε : ℝ)
    (hε : 1 - Real.log 2 / 6144 < ε) :
    {n : ℕ | (Erdos821.g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  exact infinitely_many_g_gt_power_below_log_6144 (1 - ε) (by linarith)

#print axioms eventually_pair_sieve_error_small_of_level
#print axioms eventually_pair_sieve_mass_bound
#print axioms eventually_pair_sieve_error_small_49_over_100
#print axioms eventually_pair_sieve_mass_bound_51_over_50
#print axioms primePairs_even_upper_of_level
#print axioms pairSieveBound_of_parameters
#print axioms pairSieveBound_68
#print axioms pairSieveBound_of_gt_64
#print axioms exists_sieve_constant_for_gap
#print axioms eventually_smooth_weighted_lower_68
#print axioms eventually_smooth_weighted_lower_of_gap
#print axioms fixedThetaSmoothDensity_68
#print axioms fixedThetaSmoothDensity_of_gap
#print axioms infinitely_many_g_gt_power_below_log_6528
#print axioms infinitely_many_g_gt_power_below_log_6144
#print axioms infinitely_many_g_gt_power_one_over_8864
#print axioms original_superlevel_infinite_of_epsilon_gt_log_6144

end Erdos821.OptimizedPairSieve
