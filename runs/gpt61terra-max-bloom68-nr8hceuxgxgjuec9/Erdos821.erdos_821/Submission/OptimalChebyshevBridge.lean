import Submission.CombinedSieve

/-!
# The full elementary Chebyshev budget for the pair-sieve bridge

Chebyshev's elementary lower bound for `theta` has leading coefficient
`log 2`; its two error terms are `o(x)`.  Thus every coefficient strictly
below `log 2` is available for the prime-counting lower bound.  We combine
this with the arbitrary-mean bad-prime estimate, the hyperbola pair sieve
for every `C > 32`, and the reciprocal-totient mean `19971/10000`.

The resulting fixed-power bounds are partial results: neither the endpoint
nor the all-positive-epsilon Erdős 821 conjecture is claimed.  Only the
definition of `Erdos821.g`, not either admitted assertion in the specification,
is used.
-/

open Filter Asymptotics
open Erdos821Necessary Erdos821.PrimePairBridge
open Erdos821.QuantitativePigeonhole Erdos821.QuantitativeFixedPower
open Erdos821.CombinedSieve

namespace Erdos821.OptimalChebyshevBridge

/-- The elementary Chebyshev lower bound gives every coefficient strictly
below `log 2`, not just a fixed fraction of it. -/
theorem eventually_theta_lower_of_lt_log_two (P : ℝ) (hP : P < Real.log 2) :
    ∀ᶠ x : ℝ in atTop, P * x ≤ Chebyshev.theta x := by
  let gap : ℝ := Real.log 2 - P
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (gap / 8) * Real.sqrt x := by
    have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
      (show 0 < gap / 8 by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hs : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hh : Real.log x ≤ (gap / 8) * x ^ (1 / 2 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hs] using hx
    simpa only [Real.sqrt_eq_rpow] using hh
  filter_upwards [hsmall, eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop (4 * Real.log 2 / gap)] with x hsmall hx hconstant
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hsqrt : Real.sqrt x ≤ x := (Real.sqrt_le_left hx0).2 (by nlinarith)
  have hlogx : Real.log x ≤ (gap / 8) * x :=
    hsmall.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hlog_add : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    have h := Real.log_le_log (show 0 < x + 2 by linarith) (show x + 2 ≤ 2 * x by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxpos.ne'] at h
    exact h
  have herr : 2 * Real.sqrt x * Real.log x ≤ gap / 4 * x := by
    calc
      2 * Real.sqrt x * Real.log x ≤
          2 * Real.sqrt x * ((gap / 8) * Real.sqrt x) := by gcongr
      _ = gap / 4 * (Real.sqrt x) ^ 2 := by ring
      _ = gap / 4 * x := by rw [Real.sq_sqrt hx0]
  have hconstant' : 4 * Real.log 2 ≤ gap * x := by
    have h := (div_le_iff₀ hgap).mp hconstant
    nlinarith
  have hcost : 2 * Real.log 2 + gap / 8 * x + gap / 4 * x ≤ gap * x := by
    nlinarith [mul_nonneg hgap.le hx0]
  have hcheb := Chebyshev.theta_ge' (show 1 ≤ x by linarith)
  dsimp [gap] at hlogx herr hcost
  nlinarith

/-- The full strict Chebyshev coefficient is available for the logarithmically
weighted prime count. -/
theorem eventually_primes_weighted_lower_of_lt_log_two
    (P : ℝ) (hP : P < Real.log 2) :
    ∀ᶠ X : ℕ in atTop,
      P * X ≤ (X.primesLE.card : ℝ) * Real.log X := by
  have h := tendsto_natCast_atTop_atTop.eventually
    (eventually_theta_lower_of_lt_log_two P hP)
  filter_upwards [h] with X hX
  have hθ := Chebyshev.theta_le_pi_mul_log X
  rw [← Nat.primesLE_card_eq_primeCounting] at hθ
  exact hX.trans hθ

/-- The same result stated directly with the standard prime-counting function. -/
theorem eventually_primeCounting_weighted_lower_of_lt_log_two
    (P : ℝ) (hP : P < Real.log 2) :
    ∀ᶠ X : ℕ in atTop,
      P * X ≤ (Nat.primeCounting X : ℝ) * Real.log X := by
  simpa only [Nat.primesLE_card_eq_primeCounting] using
    eventually_primes_weighted_lower_of_lt_log_two P hP

/-- Generalized bridge: any eventual weighted prime-count lower coefficient
`P` gives the whole strict budget `P - B*C*δ` for shifted-smooth primes.
No positivity assumption on `P` or `A` is needed. -/
theorem eventually_smooth_weighted_lower_of_prime_bound
    (P B C δ A : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδpos : 0 < δ)
    (hδ : δ ≤ 1 / 4) (hbudget : A + B * C * δ < P)
    (hprime : ∀ᶠ X : ℕ in atTop,
      P * X ≤ (X.primesLE.card : ℝ) * Real.log X)
    (hmean : ReciprocalTotientMeanBound B) (H : PairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  let ε : ℝ := P - B * C * δ - A
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [eventually_bad_weighted_upper_of_pair_sieve_with_mean
      B C δ ε hB hC hδpos hδ hε hmean H, hprime] with X hbad hprimes
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let L : ℝ := Real.log X
  change ((badPrimes X Y).card : ℝ) * L ≤ (B * C * δ + ε) * X at hbad
  change P * X ≤ (X.primesLE.card : ℝ) * L at hprimes
  change A * X ≤ ((smoothShiftedPrimes X Y).card : ℝ) * L
  have hcount : ((badPrimes X Y).card : ℝ) + (smoothShiftedPrimes X Y).card =
      (X.primesLE.card : ℝ) := by
    exact_mod_cast bad_add_smooth_card X Y
  have hcountscaled := congrArg (fun t : ℝ => t * L) hcount
  rw [add_mul] at hcountscaled
  have hbudget' : (B * C * δ + ε) * X + A * X = P * X := by
    dsimp [ε]
    ring
  linarith

/-- The whole strict Chebyshev budget is available with any proved pair-sieve
constant and reciprocal-totient mean. -/
theorem eventually_smooth_weighted_lower_of_pair_sieve_with_mean
    (B C δ A : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδpos : 0 < δ)
    (hδ : δ ≤ 1 / 4) (hbudget : A + B * C * δ < Real.log 2)
    (hmean : ReciprocalTotientMeanBound B) (H : PairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  let P : ℝ := (A + B * C * δ + Real.log 2) / 2
  have hP : P < Real.log 2 := by dsimp [P]; linarith
  have hbudget' : A + B * C * δ < P := by dsimp [P]; linarith
  exact eventually_smooth_weighted_lower_of_prime_bound P B C δ A hB hC hδpos hδ
    hbudget' (eventually_primes_weighted_lower_of_lt_log_two P hP) hmean H

/-- Every strict limiting budget permits an actual sieve coefficient `C > 32`.
The endpoint `C = 32` is not assumed. -/
theorem exists_sieve_constant_for_budget (B δ A : ℝ) (hB : 0 < B) (hδ : 0 < δ)
    (hbudget : A + 32 * B * δ < Real.log 2) :
    ∃ C : ℝ, 32 < C ∧ A + B * C * δ < Real.log 2 := by
  let U : ℝ := (Real.log 2 - A) / (B * δ)
  have hU : 32 < U := by
    dsimp [U]
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < B * δ)).2
    nlinarith [hbudget]
  let C : ℝ := (32 + U) / 2
  have hC : 32 < C := by dsimp [C]; linarith
  have hCU : C < U := by dsimp [C]; linarith
  have hprod : C * (B * δ) < Real.log 2 - A := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < B * δ)).mp
    simpa only [U] using hCU
  exact ⟨C, hC, by nlinarith⟩

/-- The hyperbola sieve supplies every weighted coefficient in the full
strict limiting budget `log 2 - 32*B*δ`. -/
theorem eventually_smooth_weighted_lower_of_limiting_budget
    (B δ A : ℝ) (hB : 0 < B) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hbudget : A + 32 * B * δ < Real.log 2)
    (hmean : ReciprocalTotientMeanBound B) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  obtain ⟨C, hC, hCbudget⟩ := exists_sieve_constant_for_budget B δ A hB hδpos hbudget
  exact eventually_smooth_weighted_lower_of_pair_sieve_with_mean B C δ A hB.le
    (by linarith) hδpos hδ hCbudget hmean
    (Erdos821.HyperbolaDenominator.pairSieveBound_of_gt_32 C hC)

/-- A strict positive limiting budget yields a positive weighted lower bound. -/
theorem exists_positive_weighted_lower_of_budget
    (B δ : ℝ) (hB : 0 < B) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hbudget : 32 * B * δ < Real.log 2)
    (hmean : ReciprocalTotientMeanBound B) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  let A : ℝ := (Real.log 2 - 32 * B * δ) / 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hAbudget : A + 32 * B * δ < Real.log 2 := by dsimp [A]; linarith
  exact ⟨A, hA, eventually_smooth_weighted_lower_of_limiting_budget
    B δ A hB hδpos hδ hAbudget hmean⟩

/-- For the relevant reciprocal-totient means, the entire Chebyshev gap is
inside the pair sieve's `δ ≤ 1/4` range. -/
theorem mean_gap_lt_quarter (B : ℝ) (hB : 1 ≤ B) :
    Real.log 2 / (32 * B) < 1 / 4 := by
  have hBpos : 0 < B := by linarith
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * B)).2
  nlinarith

/-- Near-linear density for shifted primes with smoothness gap strictly below
`log 2 / (32*B)`. -/
theorem fixedThetaSmoothDensity_of_mean_gap
    (B δ : ℝ) (hB : 1 ≤ B) (hmean : ReciprocalTotientMeanBound B)
    (hδ : 0 < δ) (hgap : δ < Real.log 2 / (32 * B)) :
    FixedThetaSmoothDensity (1 - δ) := by
  have hBpos : 0 < B := by linarith
  have hsmall : δ < 1 / 4 := hgap.trans (mean_gap_lt_quarter B hB)
  have hbudget : 32 * B * δ < Real.log 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * B)).mp hgap
    nlinarith
  obtain ⟨A, hA, hweighted⟩ :=
    exists_positive_weighted_lower_of_budget B δ hBpos hδ hsmall.le hbudget hmean
  exact fixed_theta_density_of_eventually_weighted (1 - δ) A (by linarith) hA hweighted

/-- Fixed-exponent consequence for any reciprocal-totient mean bound.  This
includes nonpositive `c`, but does not claim the endpoint. -/
theorem infinitely_many_g_gt_power_of_mean_bound
    (B c : ℝ) (hB : 1 ≤ B) (hmean : ReciprocalTotientMeanBound B)
    (hc : c < Real.log 2 / (32 * B)) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  have hBpos : 0 < B := by linarith
  let T : ℝ := Real.log 2 / (32 * B)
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

/-- With the verified mean `19971/10000`, every exponent strictly below the
full elementary Chebyshev/hyperbola threshold is beaten infinitely often. -/
theorem infinitely_many_g_gt_power_below_optimal_chebyshev_bound (c : ℝ)
    (hc : c < Real.log 2 / (32 * (19971 / 10000))) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  exact infinitely_many_g_gt_power_of_mean_bound (19971 / 10000) c (by norm_num)
    Erdos821.SharperTotientAverage.sum_reciprocal_totient_le_19971_div_10000 hc

/-- An explicit rational lying below the logarithmic threshold. -/
theorem one_over_93_lt_optimal_chebyshev_bound :
    (1 / 93 : ℝ) < Real.log 2 / (32 * (19971 / 10000)) := by
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 32 * (19971 / 10000))).2
  have h := Real.log_two_gt_d9
  norm_num at *
  linarith

/-- In particular, the simple rational exponent `1/93` works. -/
theorem infinitely_many_g_gt_power_one_over_93 :
    {n : ℕ | (n : ℝ) ^ (1 / (93 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite := by
  exact infinitely_many_g_gt_power_below_optimal_chebyshev_bound _
    one_over_93_lt_optimal_chebyshev_bound

/-- A rounder, though slightly weaker, rational exponent. -/
theorem infinitely_many_g_gt_power_one_over_100 :
    {n : ℕ | (n : ℝ) ^ (1 / (100 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_below_optimal_chebyshev_bound
  exact lt_trans (by norm_num : (1 / 100 : ℝ) < 1 / 93)
    one_over_93_lt_optimal_chebyshev_bound

/-- The original Erdős superlevel set is infinite for every epsilon strictly
above the displayed threshold.  This is not the all-epsilon conjecture. -/
theorem original_superlevel_infinite_of_epsilon_gt_optimal_chebyshev_bound (ε : ℝ)
    (hε : 1 - Real.log 2 / (32 * (19971 / 10000)) < ε) :
    {n : ℕ | (Erdos821.g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  exact infinitely_many_g_gt_power_below_optimal_chebyshev_bound (1 - ε) (by linarith)

/-- In particular, the original superlevel set is infinite for every
`ε ≥ 92/93`. -/
theorem original_superlevel_infinite_of_epsilon_ge_92_over_93 (ε : ℝ)
    (hε : (92 / 93 : ℝ) ≤ ε) :
    {n : ℕ | (Erdos821.g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  apply original_superlevel_infinite_of_epsilon_gt_optimal_chebyshev_bound
  have h := one_over_93_lt_optimal_chebyshev_bound
  linarith

#print axioms eventually_theta_lower_of_lt_log_two
#print axioms eventually_primes_weighted_lower_of_lt_log_two
#print axioms eventually_primeCounting_weighted_lower_of_lt_log_two
#print axioms eventually_smooth_weighted_lower_of_prime_bound
#print axioms eventually_smooth_weighted_lower_of_pair_sieve_with_mean
#print axioms exists_sieve_constant_for_budget
#print axioms eventually_smooth_weighted_lower_of_limiting_budget
#print axioms exists_positive_weighted_lower_of_budget
#print axioms mean_gap_lt_quarter
#print axioms fixedThetaSmoothDensity_of_mean_gap
#print axioms infinitely_many_g_gt_power_of_mean_bound
#print axioms infinitely_many_g_gt_power_below_optimal_chebyshev_bound
#print axioms one_over_93_lt_optimal_chebyshev_bound
#print axioms infinitely_many_g_gt_power_one_over_93
#print axioms infinitely_many_g_gt_power_one_over_100
#print axioms original_superlevel_infinite_of_epsilon_gt_optimal_chebyshev_bound
#print axioms original_superlevel_infinite_of_epsilon_ge_92_over_93

end Erdos821.OptimalChebyshevBridge
