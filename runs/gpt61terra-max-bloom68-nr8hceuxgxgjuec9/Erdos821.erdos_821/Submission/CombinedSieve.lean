import Submission.SharperSieveBridge
import Submission.HyperbolaDenominator
import Submission.SharperTotientAverage

/-!
# Combining the sharp sieve budget and reciprocal-totient mean

The finite pair decomposition is summed with an arbitrary reciprocal-totient
mean constant `B`.  Keeping the two lower-order errors as `o(X)` gives the
full strict budget `(3/4) log 2 - B*C*δ`.  The hyperbola sieve supplies every
`C > 32`; the arithmetic estimate supplies `B = 19971/10000` (or `B = 2`).

The conclusions are fixed-exponent partial results: neither the endpoint nor
the full all-epsilon Erdős 821 conjecture is asserted.  `Erdos821.g` is used
from the imported specification, but its admitted theorems are not used.
-/

open scoped BigOperators
open Finset Filter
open Erdos821Necessary Erdos821.PrimePairBridge
open Erdos821.QuantitativePigeonhole Erdos821.QuantitativeFixedPower

namespace Erdos821.CombinedSieve

/-- A uniform logarithmic upper bound for the reciprocal-totient sum. -/
def ReciprocalTotientMeanBound (B : ℝ) : Prop :=
  ∀ M : ℕ, (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) ≤
    B * (1 + Real.log M)

/-- The finite bad-prime estimate with an arbitrary reciprocal-totient mean
constant.  The pair sieve is assumed only pointwise at this stage. -/
theorem bad_le_of_pair_bounds_with_mean (X : ℕ) (δ C B : ℝ) (hX : 1 ≤ X)
    (hδ : δ ≤ 1 / 4) (hC : 0 ≤ C) (hmean : ReciprocalTotientMeanBound B)
    (hSieve : ∀ k ∈ Finset.Ioc 0 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊,
      ((primePairs X k).card : ℝ) ≤
        (C * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
          (X : ℝ) ^ (1 / 2 : ℝ)) :
    let M := ⌊(X : ℝ) ^ δ⌋₊
    ((badPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) ≤
      (C * X / (Real.log X) ^ 2) * (B * (1 + Real.log M)) +
        (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let M : ℕ := ⌊(X : ℝ) ^ δ⌋₊
  let Q : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hco : X / (Y + 1) ≤ M := cofactor_bound X δ hX
  have hM : M ≤ Q := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast hX
    · exact hδ
  have hsub : Finset.Ioc 0 (X / (Y + 1)) ⊆ Finset.Ioc 0 M :=
    Finset.Ioc_subset_Ioc_right hco
  have hbadnat : (badPrimes X Y).card ≤ ∑ k ∈ Finset.Ioc 0 M, (primePairs X k).card := by
    exact (bad_card_le_pair_sum X Y).trans (Finset.sum_le_sum_of_subset hsub)
  have hbad : ((badPrimes X Y).card : ℝ) ≤
      ∑ k ∈ Finset.Ioc 0 M, ((primePairs X k).card : ℝ) := by
    exact_mod_cast hbadnat
  have hfront : 0 ≤ C * X / (Real.log X) ^ 2 := by positivity
  have hphi := hmean M
  change ((badPrimes X Y).card : ℝ) ≤ _
  calc
    ((badPrimes X Y).card : ℝ) ≤
        ∑ k ∈ Finset.Ioc 0 M, ((primePairs X k).card : ℝ) := hbad
    _ ≤ ∑ k ∈ Finset.Ioc 0 M,
        ((C * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
          (X : ℝ) ^ (1 / 2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      apply hSieve
      exact (Finset.Ioc_subset_Ioc_right hM) hk
    _ = (C * X / (Real.log X) ^ 2) *
        (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) +
        (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc]
      simp [nsmul_eq_mul]
    _ ≤ (C * X / (Real.log X) ^ 2) * (B * (1 + Real.log M)) +
        (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      gcongr

/-- With an arbitrary positive error coefficient, the weighted bad-prime
count is eventually bounded by `(B*C*δ + ε) X`. -/
theorem eventually_bad_weighted_upper_of_pair_sieve_with_mean
    (B C δ ε : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδpos : 0 < δ)
    (hδ : δ ≤ 1 / 4) (hε : 0 < ε) (hmean : ReciprocalTotientMeanBound B)
    (H : PairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      ((badPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) * Real.log X ≤
        (B * C * δ + ε) * X := by
  filter_upwards [H,
    Erdos821.SharperSieveBridge.eventually_pair_error_le δ (ε / 2) hδ (by positivity),
    Erdos821.SharperSieveBridge.eventually_div_log_le_mul (B * C) (ε / 2) (by positivity),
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
  have hmain : (C * X / L ^ 2) * (B * (1 + Real.log M)) * L ≤
      (B * C * δ) * X + (B * C * X) / L := by
    have hfactor : B * (1 + Real.log M) ≤ B * (1 + δ * L) := by
      apply mul_le_mul_of_nonneg_left _ hB
      linarith
    calc
      (C * X / L ^ 2) * (B * (1 + Real.log M)) * L ≤
          (C * X / L ^ 2) * (B * (1 + δ * L)) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hfront) hLpos.le
      _ = (B * C * δ) * X + (B * C * X) / L := by
        field_simp [ne_of_gt hLpos]
        ring
  have hbad := bad_le_of_pair_bounds_with_mean X δ C B (by omega) hδ hC hmean hS
  change ((badPrimes X Y).card : ℝ) ≤
    (C * X / L ^ 2) * (B * (1 + Real.log M)) +
      (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) at hbad
  change (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * L ≤ (ε / 2) * X at herror
  change (B * C * X) / L ≤ (ε / 2) * X at hinv
  change ((badPrimes X Y).card : ℝ) * L ≤ (B * C * δ + ε) * X
  calc
    ((badPrimes X Y).card : ℝ) * L ≤
        (C * X / L ^ 2) * (B * (1 + Real.log M)) * L +
          (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * L := by
      simpa only [add_mul] using mul_le_mul_of_nonneg_right hbad hLpos.le
    _ ≤ ((B * C * δ) * X + (B * C * X) / L) + (ε / 2) * X :=
      add_le_add hmain herror
    _ ≤ ((B * C * δ) * X + (ε / 2) * X) + (ε / 2) * X := by
      linarith [hinv]
    _ = (B * C * δ + ε) * X := by ring

/-- Every `A` strictly below the budget `(3/4) log 2 - B*C*δ` is an
eventual weighted lower bound for shifted-smooth primes. -/
theorem eventually_smooth_weighted_lower_of_pair_sieve_with_mean
    (B C δ A : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδpos : 0 < δ)
    (hδ : δ ≤ 1 / 4) (hA : A < (3 / 4 : ℝ) * Real.log 2 - B * C * δ)
    (hmean : ReciprocalTotientMeanBound B) (H : PairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  let ε : ℝ := (3 / 4 : ℝ) * Real.log 2 - B * C * δ - A
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [eventually_bad_weighted_upper_of_pair_sieve_with_mean
      B C δ ε hB hC hδpos hδ hε hmean H,
    eventually_primes_weighted_lower] with X hbad hprimes
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let L : ℝ := Real.log X
  change ((badPrimes X Y).card : ℝ) * L ≤ (B * C * δ + ε) * X at hbad
  change (3 / 4 : ℝ) * Real.log 2 * X ≤ (X.primesLE.card : ℝ) * L at hprimes
  change A * X ≤ ((smoothShiftedPrimes X Y).card : ℝ) * L
  have hcount : ((badPrimes X Y).card : ℝ) + (smoothShiftedPrimes X Y).card =
      (X.primesLE.card : ℝ) := by
    exact_mod_cast bad_add_smooth_card X Y
  have hcountscaled := congrArg (fun t : ℝ => t * L) hcount
  rw [add_mul] at hcountscaled
  have hbudget : (B * C * δ + ε) * X + A * X =
      (3 / 4 : ℝ) * Real.log 2 * X := by
    dsimp [ε]
    ring
  linarith

/-- Every strict budget at the limiting constant 32 is attained by some
actual sieve constant `C > 32`. -/
theorem exists_sieve_constant_for_budget (B δ A : ℝ) (hB : 0 < B) (hδ : 0 < δ)
    (hbudget : A + 32 * B * δ < (3 / 4 : ℝ) * Real.log 2) :
    ∃ C : ℝ, 32 < C ∧ A + B * C * δ < (3 / 4 : ℝ) * Real.log 2 := by
  let U : ℝ := ((3 / 4 : ℝ) * Real.log 2 - A) / (B * δ)
  have hU : 32 < U := by
    dsimp [U]
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < B * δ)).2
    nlinarith [hbudget]
  let C : ℝ := (32 + U) / 2
  have hC : 32 < C := by dsimp [C]; linarith
  have hCU : C < U := by dsimp [C]; linarith
  have hprod : C * (B * δ) < (3 / 4 : ℝ) * Real.log 2 - A := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < B * δ)).mp
    simpa only [U] using hCU
  exact ⟨C, hC, by nlinarith⟩

/-- The hyperbola sieve gives the whole strict limiting budget for any
proved reciprocal-totient mean. -/
theorem eventually_smooth_weighted_lower_of_limiting_budget
    (B δ A : ℝ) (hB : 0 < B) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hbudget : A + 32 * B * δ < (3 / 4 : ℝ) * Real.log 2)
    (hmean : ReciprocalTotientMeanBound B) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  obtain ⟨C, hC, hCbudget⟩ := exists_sieve_constant_for_budget B δ A hB hδpos hbudget
  exact eventually_smooth_weighted_lower_of_pair_sieve_with_mean B C δ A hB.le
    (by linarith) hδpos hδ (by linarith) hmean
    (Erdos821.HyperbolaDenominator.pairSieveBound_of_gt_32 C hC)

/-- A strict positive budget yields a positive weighted lower bound. -/
theorem exists_positive_weighted_lower_of_budget
    (B δ : ℝ) (hB : 0 < B) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hbudget : 32 * B * δ < (3 / 4 : ℝ) * Real.log 2)
    (hmean : ReciprocalTotientMeanBound B) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  let A : ℝ := ((3 / 4 : ℝ) * Real.log 2 - 32 * B * δ) / 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hAbudget : A + 32 * B * δ < (3 / 4 : ℝ) * Real.log 2 := by
    dsimp [A]
    linarith
  exact ⟨A, hA, eventually_smooth_weighted_lower_of_limiting_budget
    B δ A hB hδpos hδ hAbudget hmean⟩

/-- For the relevant mean constants the full logarithmic gap lies inside
the `δ ≤ 1/4` range required by the pair sieve. -/
theorem mean_gap_lt_quarter (B : ℝ) (hB : 1 ≤ B) :
    ((3 / 4 : ℝ) * Real.log 2) / (32 * B) < 1 / 4 := by
  have hBpos : 0 < B := by linarith
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * B)).2
  nlinarith

/-- Near-linear density of `X^(1-δ)`-smooth shifted primes for every
positive gap within the combined budget. -/
theorem fixedThetaSmoothDensity_of_mean_gap
    (B δ : ℝ) (hB : 1 ≤ B) (hmean : ReciprocalTotientMeanBound B)
    (hδ : 0 < δ) (hgap : δ < ((3 / 4 : ℝ) * Real.log 2) / (32 * B)) :
    FixedThetaSmoothDensity (1 - δ) := by
  have hBpos : 0 < B := by linarith
  have hsmall : δ < 1 / 4 := hgap.trans (mean_gap_lt_quarter B hB)
  have hbudget : 32 * B * δ < (3 / 4 : ℝ) * Real.log 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * B)).mp hgap
    nlinarith
  obtain ⟨A, hA, hweighted⟩ :=
    exists_positive_weighted_lower_of_budget B δ hBpos hδ hsmall.le hbudget hmean
  exact fixed_theta_density_of_eventually_weighted (1 - δ) A (by linarith) hA hweighted

/-- General fixed-exponent consequence of any reciprocal-totient mean bound.
The conclusion includes nonpositive `c`, and is strict at the endpoint. -/
theorem infinitely_many_g_gt_power_of_mean_bound
    (B c : ℝ) (hB : 1 ≤ B) (hmean : ReciprocalTotientMeanBound B)
    (hc : c < ((3 / 4 : ℝ) * Real.log 2) / (32 * B)) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  have hBpos : 0 < B := by linarith
  let T : ℝ := ((3 / 4 : ℝ) * Real.log 2) / (32 * B)
  let δ : ℝ := (max c 0 + T) / 2
  have hT : 0 < T := by dsimp [T]; positivity
  have hmax : max c 0 < T := max_lt hc hT
  have hδpos : 0 < δ := by dsimp [δ]; linarith [le_max_right c 0]
  have hδgap : δ < T := by dsimp [δ]; linarith
  have hcδ : c < δ := by dsimp [δ]; linarith [le_max_left c 0]
  have hδsmall : δ < 1 / 4 := hδgap.trans (mean_gap_lt_quarter B hB)
  apply infinitely_many_g_gt_power_of_fixed_smooth_density
    (1 - δ) c (by linarith) (by linarith) (by linarith)
  exact fixedThetaSmoothDensity_of_mean_gap B δ hB hmean hδpos hδgap

/-- The main combined fixed-exponent result, with the verified mean 1.9971
and all sieve constants strictly above 32. -/
theorem infinitely_many_g_gt_power_below_combined_bound (c : ℝ)
    (hc : c < ((3 / 4 : ℝ) * Real.log 2) / (32 * (19971 / 10000))) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_of_mean_bound (19971 / 10000) c (by norm_num)
    Erdos821.SharperTotientAverage.sum_reciprocal_totient_le_19971_div_10000
  exact hc

/-- In particular, the convenient positive rational exponent `1/123` works. -/
theorem infinitely_many_g_gt_power_one_over_123 :
    {n : ℕ | (n : ℝ) ^ (1 / (123 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_below_combined_bound
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 32 * (19971 / 10000))).2
  have h := Real.log_two_gt_d9
  norm_num at *
  linarith

/-- The simpler mean bound `B = 2` gives the slightly smaller threshold
`3 log 2 / 256`. -/
theorem infinitely_many_g_gt_power_below_three_log_two_over_256 (c : ℝ)
    (hc : c < 3 * Real.log 2 / 256) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_of_mean_bound 2 c (by norm_num)
    Erdos821.TotientAverage.sum_reciprocal_totient_le_two
  nlinarith

/-- Restatement in the original superlevel notation, restricted to epsilon
above the displayed threshold. -/
theorem original_superlevel_infinite_of_epsilon_gt_combined_bound (ε : ℝ)
    (hε : 1 - ((3 / 4 : ℝ) * Real.log 2) / (32 * (19971 / 10000)) < ε) :
    {n : ℕ | (Erdos821.g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  exact infinitely_many_g_gt_power_below_combined_bound (1 - ε) (by linarith)

#print axioms bad_le_of_pair_bounds_with_mean
#print axioms eventually_bad_weighted_upper_of_pair_sieve_with_mean
#print axioms eventually_smooth_weighted_lower_of_pair_sieve_with_mean
#print axioms eventually_smooth_weighted_lower_of_limiting_budget
#print axioms exists_positive_weighted_lower_of_budget
#print axioms fixedThetaSmoothDensity_of_mean_gap
#print axioms infinitely_many_g_gt_power_of_mean_bound
#print axioms infinitely_many_g_gt_power_below_combined_bound
#print axioms infinitely_many_g_gt_power_one_over_123
#print axioms infinitely_many_g_gt_power_below_three_log_two_over_256
#print axioms original_superlevel_infinite_of_epsilon_gt_combined_bound

end Erdos821.CombinedSieve
