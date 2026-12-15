import Submission.OptimizedPairSieve

/-!
# Sharp-budget sieve-to-smooth-prime bridge

We retain the coefficient `6 * C * δ` in the bad-prime estimate, rather
than absorbing the constant term and the sieve error into fixed fractions of
the prime-counting lower bound.  Both errors are bounded by `ε * X` for
*every* `ε > 0`.  Consequently every `A` strictly below the available
budget works, not merely one hardcoded positive value.

This file proves fixed-exponent consequences only; it does not establish
Erdős 821 for all positive epsilon.  The definition of `g` is imported via
`Submission.Spec`, but neither admitted statement in that file is used.
-/

open Filter
open Erdos821Necessary Erdos821.PrimePairBridge
open Erdos821.OptimizedPairSieve
open Erdos821.QuantitativePigeonhole Erdos821.QuantitativeFixedPower

namespace Erdos821.SharperSieveBridge

/-- The accumulated square-root error, after multiplying by `log X`, is
`o(X)`: the estimate holds for an arbitrarily small positive coefficient. -/
theorem eventually_pair_error_le (δ ε : ℝ) (hδ : δ ≤ 1 / 4) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (⌊(X : ℝ) ^ δ⌋₊ : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ≤
        ε * X := by
  have hsmall := eventually_log_le_power (1 / 4) ε (by norm_num) hε
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with X hlog hX
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hxone
  have hM : (⌊(X : ℝ) ^ δ⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (⌊(X : ℝ) ^ δ⌋₊ : ℝ) ≤ (X : ℝ) ^ δ :=
        Nat.floor_le (Real.rpow_nonneg hxpos.le _)
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxone hδ
  have hprod : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) *
      (X : ℝ) ^ (1 / 4 : ℝ) = X := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    norm_num
  calc
    (⌊(X : ℝ) ^ δ⌋₊ : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ≤
        ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) *
          (ε * (X : ℝ) ^ (1 / 4 : ℝ)) := by
      gcongr
    _ = ε * ((X : ℝ) ^ (1 / 4 : ℝ) *
        (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = ε * X := by rw [hprod]

/-- The remaining constant part of the main term is `o(X)`.  The numerator
`B` is arbitrary and the error coefficient `ε` can be arbitrarily small. -/
theorem eventually_div_log_le_mul (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, B * X / Real.log X ≤ ε * X := by
  have hlarge : ∀ᶠ X : ℕ in atTop, B / ε ≤ Real.log X := by
    have h := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (B / ε)
    simpa only [Function.comp_apply] using h
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ)] with X hlargeX hX
  have hlog : 0 < Real.log X := by
    apply Real.log_pos
    exact_mod_cast (show 1 < X by omega)
  have hB : B ≤ ε * Real.log X := by
    have hh := (div_le_iff₀ hε).mp hlargeX
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hB (show 0 ≤ (X : ℝ) by positivity)
  apply (div_le_iff₀ hlog).2
  nlinarith

/-- Norm-based little-o form of the accumulated pair-sieve error. -/
theorem pair_error_isLittleO (δ : ℝ) (hδ : δ ≤ 1 / 4) :
    Asymptotics.IsLittleO atTop
      (fun X : ℕ => (⌊(X : ℝ) ^ δ⌋₊ : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log X)
      (fun X : ℕ => (X : ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [eventually_pair_error_le δ ε hδ hε, eventually_ge_atTop (2 : ℕ)]
    with X hbound hX
  have hx0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hnonneg : 0 ≤ (⌊(X : ℝ) ^ δ⌋₊ : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) *
      Real.log X := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx0 _))
      (Real.log_nonneg hxone)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hx0] using hbound

/-- Norm-based little-o form of the constant main-term error.  This also
holds for a signed coefficient `B`. -/
theorem div_log_error_isLittleO (B : ℝ) :
    Asymptotics.IsLittleO atTop (fun X : ℕ => B * X / Real.log X)
      (fun X : ℕ => (X : ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [eventually_div_log_le_mul |B| ε hε, eventually_ge_atTop (2 : ℕ)]
    with X hbound hX
  have hx0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hxone
  simpa only [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hx0,
    abs_of_nonneg hlog0] using hbound

/-- With any `ε > 0`, the logarithmically weighted number of bad primes is
at most `(6 C δ + ε) X` eventually.  No fixed fraction of the available
prime-counting budget is spent on either error term. -/
theorem eventually_bad_weighted_upper_of_pair_sieve
    (C δ ε : ℝ) (hC : 0 ≤ C) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hε : 0 < ε) (H : PairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      ((badPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) * Real.log X ≤
        (6 * C * δ + ε) * X := by
  filter_upwards [H, eventually_pair_error_le δ (ε / 2) hδ (by positivity),
    eventually_div_log_le_mul (6 * C) (ε / 2) (by positivity),
    eventually_ge_atTop (2 : ℕ)] with X hS herror hinv hX
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let M : ℕ := ⌊(X : ℝ) ^ δ⌋₊
  let L : ℝ := Real.log X
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hLpos : 0 < L := by
    dsimp [L]
    apply Real.log_pos
    exact_mod_cast (show 1 < X by omega)
  have hM1 : 1 ≤ M := by
    dsimp [M]
    apply Nat.le_floor
    simpa using Real.one_le_rpow hxone hδpos.le
  have hMrpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMle : (M : ℝ) ≤ (X : ℝ) ^ δ := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hlogM : Real.log M ≤ δ * L := by
    have h := Real.log_le_log hMrpos hMle
    rw [Real.log_rpow hxpos] at h
    exact h
  have hfront : 0 ≤ C * X / L ^ 2 := by positivity
  have hmain : (C * X / L ^ 2) * (6 * (1 + Real.log M)) * L ≤
      (6 * C * δ) * X + (6 * C * X) / L := by
    have hfactor : 6 * (1 + Real.log M) ≤ 6 * (1 + δ * L) := by linarith
    calc
      (C * X / L ^ 2) * (6 * (1 + Real.log M)) * L ≤
          (C * X / L ^ 2) * (6 * (1 + δ * L)) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hfront) hLpos.le
      _ = (6 * C * δ) * X + (6 * C * X) / L := by
        field_simp [ne_of_gt hLpos]
        ring
  have hbad := bad_le_of_pair_bounds X δ C (by omega) hδ hC hS
  change ((badPrimes X Y).card : ℝ) ≤
    (C * X / L ^ 2) * (6 * (1 + Real.log M)) +
      (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) at hbad
  change (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * L ≤ (ε / 2) * X at herror
  change (6 * C * X) / L ≤ (ε / 2) * X at hinv
  change ((badPrimes X Y).card : ℝ) * L ≤ (6 * C * δ + ε) * X
  calc
    ((badPrimes X Y).card : ℝ) * L ≤
        (C * X / L ^ 2) * (6 * (1 + Real.log M)) * L +
          (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * L := by
      simpa only [add_mul] using mul_le_mul_of_nonneg_right hbad hLpos.le
    _ ≤ ((6 * C * δ) * X + (6 * C * X) / L) + (ε / 2) * X :=
      add_le_add hmain herror
    _ ≤ ((6 * C * δ) * X + (ε / 2) * X) + (ε / 2) * X := by
      linarith [hinv]
    _ = (6 * C * δ + ε) * X := by ring

/-- For a fixed pair-sieve constant, *any* `A` strictly below the exact
budget `(3/4) log 2 - 6 C δ` is an eventual weighted lower bound.  The
hypothesis `A > 0` is unnecessary for this stronger form. -/
theorem eventually_smooth_weighted_lower_of_pair_sieve
    (C δ A : ℝ) (hC : 0 ≤ C) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hA : A < (3 / 4 : ℝ) * Real.log 2 - 6 * C * δ) (H : PairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  let ε : ℝ := (3 / 4 : ℝ) * Real.log 2 - 6 * C * δ - A
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [eventually_bad_weighted_upper_of_pair_sieve C δ ε hC hδpos hδ hε H,
    eventually_primes_weighted_lower] with X hbad hprimes
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let L : ℝ := Real.log X
  change ((badPrimes X Y).card : ℝ) * L ≤ (6 * C * δ + ε) * X at hbad
  change (3 / 4 : ℝ) * Real.log 2 * X ≤ (X.primesLE.card : ℝ) * L at hprimes
  change A * X ≤ ((smoothShiftedPrimes X Y).card : ℝ) * L
  have hcount : ((badPrimes X Y).card : ℝ) + (smoothShiftedPrimes X Y).card =
      (X.primesLE.card : ℝ) := by
    exact_mod_cast bad_add_smooth_card X Y
  have hcountscaled := congrArg (fun t : ℝ => t * L) hcount
  rw [add_mul] at hcountscaled
  have hbudget : (6 * C * δ + ε) * X + A * X =
      (3 / 4 : ℝ) * Real.log 2 * X := by
    dsimp [ε]
    ring
  linarith

/-- The strict coefficient inequality supplies some positive weighted lower
bound, as requested; the previous theorem shows that every positive `A`
inside the strict budget is actually available. -/
theorem exists_positive_weighted_lower_of_pair_sieve
    (C δ : ℝ) (hC : 0 ≤ C) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hbudget : 6 * C * δ < (3 / 4 : ℝ) * Real.log 2) (H : PairSieveBound C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  let A : ℝ := ((3 / 4 : ℝ) * Real.log 2 - 6 * C * δ) / 2
  have hApos : 0 < A := by dsimp [A]; linarith
  have hA : A < (3 / 4 : ℝ) * Real.log 2 - 6 * C * δ := by
    dsimp [A]
    linarith
  exact ⟨A, hApos, eventually_smooth_weighted_lower_of_pair_sieve
    C δ A hC hδpos hδ hA H⟩

/-- The limiting gap is in the range where the finite pair-sieve bound
applies. -/
theorem log_sieve_gap_lt_quarter : Real.log 2 / 512 < 1 / 4 := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  nlinarith

/-- If `A` fits in the limiting budget, one can choose `C > 64` sufficiently
close to 64 so that it still fits in the actual, strict sieve budget. -/
theorem exists_sieve_constant_for_budget (δ A : ℝ) (hδ : 0 < δ)
    (hbudget : A + 384 * δ < (3 / 4 : ℝ) * Real.log 2) :
    ∃ C : ℝ, 64 < C ∧ A + 6 * C * δ < (3 / 4 : ℝ) * Real.log 2 := by
  let U : ℝ := ((3 / 4 : ℝ) * Real.log 2 - A) / (6 * δ)
  have hU : 64 < U := by
    dsimp [U]
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * δ)).2
    nlinarith [hbudget]
  let C : ℝ := (64 + U) / 2
  have hC : 64 < C := by dsimp [C]; linarith
  have hCU : C < U := by dsimp [C]; linarith
  have hprod : C * (6 * δ) < (3 / 4 : ℝ) * Real.log 2 - A := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * δ)).mp
    simpa only [U] using hCU
  exact ⟨C, hC, by nlinarith⟩

/-- The optimized sieve gives the *entire* limiting weighted budget:
any `A < (3/4) log 2 - 384 δ` works, for each fixed `δ` in the range of
the pair sieve. -/
theorem eventually_smooth_weighted_lower_of_optimized_budget
    (δ A : ℝ) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hbudget : A + 384 * δ < (3 / 4 : ℝ) * Real.log 2) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  obtain ⟨C, hC, hCbudget⟩ := exists_sieve_constant_for_budget δ A hδpos hbudget
  exact eventually_smooth_weighted_lower_of_pair_sieve C δ A (by linarith)
    hδpos hδ (by linarith) (pairSieveBound_of_gt_64 C hC)

/-- For every positive gap below `log 2 / 512`, there is a positive
weighted lower bound for shifted-smooth primes. -/
theorem exists_positive_weighted_lower_of_gap (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ < Real.log 2 / 512) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  have hgap' : 512 * δ < Real.log 2 := by
    have h := (lt_div_iff₀ (show (0 : ℝ) < 512 by norm_num)).mp hgap
    linarith
  have hbudget : 384 * δ < (3 / 4 : ℝ) * Real.log 2 := by nlinarith
  have hδsmall : δ ≤ 1 / 4 := le_of_lt (hgap.trans log_sieve_gap_lt_quarter)
  let A : ℝ := ((3 / 4 : ℝ) * Real.log 2 - 384 * δ) / 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hAbudget : A + 384 * δ < (3 / 4 : ℝ) * Real.log 2 := by
    dsimp [A]
    linarith
  exact ⟨A, hA, eventually_smooth_weighted_lower_of_optimized_budget
    δ A hδ hδsmall hAbudget⟩

/-- The weighted estimate gives near-linear density at the fixed smoothness
exponent `1 - δ`, with every positive density loss. -/
theorem fixedThetaSmoothDensity_of_gap (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ < Real.log 2 / 512) : FixedThetaSmoothDensity (1 - δ) := by
  obtain ⟨A, hA, hweighted⟩ := exists_positive_weighted_lower_of_gap δ hδ hgap
  have hsmall : δ < 1 / 4 := hgap.trans log_sieve_gap_lt_quarter
  exact fixed_theta_density_of_eventually_weighted (1 - δ) A (by linarith) hA hweighted

/-- Every real exponent strictly below `log 2 / 512` is beaten by infinitely
many inverse-totient fibers.  This includes negative exponents. -/
theorem infinitely_many_g_gt_power_below_log_512 (c : ℝ)
    (hc : c < Real.log 2 / 512) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  let B : ℝ := Real.log 2 / 512
  let δ : ℝ := (max c 0 + B) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hmax : max c 0 < B := max_lt hc hB
  have hδpos : 0 < δ := by dsimp [δ]; linarith [le_max_right c 0]
  have hδgap : δ < Real.log 2 / 512 := by dsimp [δ, B] at *; linarith
  have hcδ : c < δ := by dsimp [δ]; linarith [le_max_left c 0]
  have hδsmall : δ < 1 / 4 := hδgap.trans log_sieve_gap_lt_quarter
  apply infinitely_many_g_gt_power_of_fixed_smooth_density
    (1 - δ) c (by linarith) (by linarith) (by linarith)
  exact fixedThetaSmoothDensity_of_gap δ hδpos hδgap

/-- A concrete positive rational exponent, below the sharp logarithmic
threshold, to illustrate the fixed-power result. -/
theorem infinitely_many_g_gt_power_one_over_739 :
    {n : ℕ | (n : ℝ) ^ (1 / (739 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_below_log_512
  have h := Real.log_two_gt_d9
  nlinarith

/-- The same infinite superlevel set as in the original epsilon question,
but only in the indicated restricted range.  No endpoint is asserted. -/
theorem original_superlevel_infinite_of_epsilon_gt_log_512 (ε : ℝ)
    (hε : 1 - Real.log 2 / 512 < ε) :
    {n : ℕ | (Erdos821.g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  exact infinitely_many_g_gt_power_below_log_512 (1 - ε) (by linarith)

#print axioms eventually_pair_error_le
#print axioms eventually_div_log_le_mul
#print axioms pair_error_isLittleO
#print axioms div_log_error_isLittleO
#print axioms eventually_bad_weighted_upper_of_pair_sieve
#print axioms eventually_smooth_weighted_lower_of_pair_sieve
#print axioms exists_positive_weighted_lower_of_pair_sieve
#print axioms eventually_smooth_weighted_lower_of_optimized_budget
#print axioms exists_positive_weighted_lower_of_gap
#print axioms fixedThetaSmoothDensity_of_gap
#print axioms infinitely_many_g_gt_power_below_log_512
#print axioms infinitely_many_g_gt_power_one_over_739
#print axioms original_superlevel_infinite_of_epsilon_gt_log_512

end Erdos821.SharperSieveBridge
