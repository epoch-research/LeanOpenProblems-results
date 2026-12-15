import Submission.QuantitativePigeonhole
import Submission.PairSieve

/-!
# Unconditional quantitative inverse-totient powers

The sieve's weighted lower bound `A X ≤ M(X) log X` gives near-linear
smooth-prime counts for every positive loss, not just for one fixed loss.
The quantitative bridge then yields every exponent below the smoothness gap.
We record the requested `1/285000` range, and also the slightly stronger
range obtained by using the full numerical budget of `pairSieveBound_2048`.
No claim is made at the boundary exponent.
-/

open Filter
open Erdos821Necessary Erdos821.PrimePairBridge
open Erdos821.QuantitativePigeonhole

namespace Erdos821.QuantitativeFixedPower

/-- A positive weighted lower bound `A X / log X` entails the full
near-linear density criterion at the given fixed smoothness exponent. -/
theorem fixed_theta_density_of_eventually_weighted (theta A : ℝ)
    (htheta : 0 ≤ theta) (hA : 0 < A)
    (H : ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ theta⌋₊).card : ℝ) * Real.log X) :
    FixedThetaSmoothDensity theta := by
  intro eta heta N
  have hlog := eventually_log_le_power eta (A / 2) heta (by positivity)
  have hgood : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (1 - eta) <
        (shiftedSmoothCount X ((X : ℝ) ^ theta) : ℝ) := by
    filter_upwards [H, hlog, eventually_ge_atTop (2 : ℕ)] with X hD hL hX
    have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hLpos : 0 < Real.log X := by
      apply Real.log_pos
      exact_mod_cast (show 1 < X by omega)
    have hpowpos : 0 < (X : ℝ) ^ (1 - eta) := Real.rpow_pos_of_pos hxpos _
    have hprod : (X : ℝ) ^ (1 - eta) * (X : ℝ) ^ eta = X := by
      rw [← Real.rpow_add hxpos]
      simp
    have hsmallmul : (X : ℝ) ^ (1 - eta) * Real.log X ≤ (A / 2) * X := by
      calc
        (X : ℝ) ^ (1 - eta) * Real.log X ≤
            (X : ℝ) ^ (1 - eta) * ((A / 2) * (X : ℝ) ^ eta) :=
          mul_le_mul_of_nonneg_left hL hpowpos.le
        _ = (A / 2) * ((X : ℝ) ^ (1 - eta) * (X : ℝ) ^ eta) := by ring
        _ = (A / 2) * X := by rw [hprod]
    have hstrict : (X : ℝ) ^ (1 - eta) * Real.log X <
        ((smoothShiftedPrimes X ⌊(X : ℝ) ^ theta⌋₊).card : ℝ) * Real.log X := by
      have hpositive : 0 < A * (X : ℝ) := by positivity
      linarith
    have hcount : (X : ℝ) ^ (1 - eta) <
        ((smoothShiftedPrimes X ⌊(X : ℝ) ^ theta⌋₊).card : ℝ) :=
      lt_of_mul_lt_mul_right hstrict hLpos.le
    rw [shiftedSmoothCount_nat_rpow X theta (by omega) htheta]
    exact hcount
  obtain ⟨B, hB⟩ := eventually_atTop.mp hgood
  let X := max B (N + 1)
  exact ⟨X, by dsimp [X]; omega, hB X (le_max_left _ _)⟩

/-- The exact fixed smoothness exponent stated in `PairSieve.lean` has the
near-linear density property for every positive loss. -/
theorem fixedThetaSmoothDensity_285000 :
    FixedThetaSmoothDensity (1 - 1 / (285000 : ℝ)) := by
  apply fixed_theta_density_of_eventually_weighted _ (Real.log 2 / 2)
    (by norm_num) (by positivity)
  exact Erdos821.PairSieve.eventually_explicit_smooth_primes

/-- The complete constant budget of the proven pair sieve also supplies the
near-linear density property for any admissible positive smoothness gap. -/
theorem fixed_theta_density_of_pair_sieve (delta : ℝ)
    (hdelta : 0 < delta) (hsmall : delta ≤ 1 / 4)
    (hbudget : 12 * (2048 : ℝ) * delta ≤ Real.log 2 / 8) :
    FixedThetaSmoothDensity (1 - delta) := by
  apply fixed_theta_density_of_eventually_weighted _ (Real.log 2 / 2)
    (by linarith) (by positivity)
  exact eventually_smooth_weighted_lower_of_pair_sieve 2048 delta (by norm_num)
    hdelta hsmall hbudget Erdos821.PairSieve.pairSieveBound_2048

/-- Every exponent strictly smaller than an admissible sieve gap is beaten
infinitely often. -/
theorem infinitely_many_g_gt_power_of_pair_sieve_budget (delta c : ℝ)
    (hdelta : 0 < delta) (hsmall : delta ≤ 1 / 4)
    (hbudget : 12 * (2048 : ℝ) * delta ≤ Real.log 2 / 8)
    (hc : c < delta) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_of_fixed_smooth_density (1 - delta) c
    (by linarith) (by linarith) (by linarith)
  exact fixed_theta_density_of_pair_sieve delta hdelta hsmall hbudget

/-- Using the full sieve budget, the admissible smoothness gap is
`log(2)/196608`. -/
theorem infinitely_many_g_gt_power_below_log_sieve_bound (c : ℝ)
    (hc : c < Real.log 2 / 196608) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  have hdelta : 0 < Real.log 2 / 196608 := by positivity
  have hsmall : Real.log 2 / 196608 ≤ 1 / 4 := by nlinarith
  have hbudget : 12 * (2048 : ℝ) * (Real.log 2 / 196608) ≤ Real.log 2 / 8 := by
    have heq : 12 * (2048 : ℝ) * (Real.log 2 / 196608) = Real.log 2 / 8 := by ring
    exact heq.le
  exact infinitely_many_g_gt_power_of_pair_sieve_budget _ c hdelta hsmall hbudget hc

/-- The requested range, directly using the explicit `1-1/285000` density
from `PairSieve.lean`.  Nonpositive exponents are included as well. -/
theorem infinitely_many_g_gt_power_below_one_over_285000 (c : ℝ)
    (hc : c < 1 / 285000) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_of_fixed_smooth_density
    (1 - 1 / (285000 : ℝ)) c (by norm_num) (by norm_num) (by linarith)
  exact fixedThetaSmoothDensity_285000

/-- A single explicit rational exponent, just below the logarithmic sieve
bound, more than six times the old `1/1710001` exponent. -/
theorem infinitely_many_g_gt_explicit_power_283646 :
    {n : ℕ | (n : ℝ) ^ (1 / (283646 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_below_log_sieve_bound
  have h := Real.log_two_gt_d9
  nlinarith

/-- The exact superlevel set from Erdős 821 is infinite for every epsilon
above the displayed threshold.  This does not prove the all-epsilon claim. -/
theorem original_superlevel_infinite_of_epsilon_gt_sieve_bound (ε : ℝ)
    (hε : 1 - Real.log 2 / 196608 < ε) :
    {n : ℕ | (Erdos821.g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  exact infinitely_many_g_gt_power_below_log_sieve_bound (1 - ε) (by linarith)

#print axioms fixed_theta_density_of_eventually_weighted
#print axioms fixedThetaSmoothDensity_285000
#print axioms fixed_theta_density_of_pair_sieve
#print axioms infinitely_many_g_gt_power_of_pair_sieve_budget
#print axioms infinitely_many_g_gt_power_below_log_sieve_bound
#print axioms infinitely_many_g_gt_power_below_one_over_285000
#print axioms infinitely_many_g_gt_explicit_power_283646
#print axioms original_superlevel_infinite_of_epsilon_gt_sieve_bound

end Erdos821.QuantitativeFixedPower
