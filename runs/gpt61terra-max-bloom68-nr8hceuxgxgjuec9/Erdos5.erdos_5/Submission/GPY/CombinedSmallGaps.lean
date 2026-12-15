import Submission.GPY.CombinedMomentLimits
import Submission.GPY.BVFromSW
import Submission.GPY.PositiveEllReduction

/-!
# Small prime gaps from maximal BV, using finite highly smoothed weights

All local divisor asymptotics, Gallagher averaging, and the finite positive
GPY model used here are proved in the imported files.  This file assembles
those results into the exact cofinal `C = 0` conclusion, conditional only on
the explicitly formulated maximal Bombieri--Vinogradov proposition.  The
verified Vaughan mean then reduces that input to small-conductor
Siegel--Walfisz.  Neither distribution proposition is asserted here as an
unconditional theorem or an axiom.
-/

open Filter Real Finset Set
open scoped Topology BigOperators
set_option maxHeartbeats 9000000
namespace GPY.CombinedSmallGaps
open GPY.Bridge GPY.Detector GPY.BVQuantitative GPY.BVStandard
open GPY.SmallConductors GPY.BVFromSW GPY.PositiveEllReduction
open GPY.HighSmoothTail GPY.SmoothPolynomial GPY.SmoothModelConstants
open GPY.CombinedLocal GPY.CombinedMomentLimits GPY.CombinedLocalScaling
open GPY.MixedCombination

/-- At the mass degree, the combined mixed constant is exactly the beta
quadratic form of the explicitly constructed smoothing polynomial. -/
theorem combinedConstant_mass_eq_smooth (k ell q N : ℕ) :
    combinedConstant k k (smoothRemainder ell q N).support
      (smoothDegree ell q) (smoothCoefficient ell q N) =
        smoothMassConstant k ell q N := by
  unfold combinedConstant smoothMassConstant
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' : k + smoothDegree ell q i - k = smoothDegree ell q i := by omega
  have hj' : k + smoothDegree ell q j - k = smoothDegree ell q j := by omega
  rw [hi', hj']

/-- At an inside shift, the reduced pole degree raises each normalized
monomial degree by one, giving the primitive beta form. -/
theorem combinedConstant_inside_eq_smooth (k ell q N : ℕ) (hk : 0 < k) :
    combinedConstant k (k - 1) (smoothRemainder ell q N).support
      (smoothDegree ell q) (smoothCoefficient ell q N) =
        smoothInsideConstant k ell q N := by
  unfold combinedConstant smoothInsideConstant
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' : k + smoothDegree ell q i - (k - 1) = smoothDegree ell q i + 1 := by omega
  have hj' : k + smoothDegree ell q j - (k - 1) = smoothDegree ell q j + 1 := by omega
  rw [hi', hj']

/-- Maximal BV gives cofinally positive detector moments for every positive
logarithmic window, using an explicitly finite high-smoothing combination. -/
theorem cofinal_combined_positive_moments (hBV : GPYMaxBV)
    (eta : ℝ) (heta : 0 < eta) :
    ∀ X₀ : ℕ, ∃ X k ell N : ℕ, ∃ δ : ℝ,
      X₀ ≤ X ∧ window eta X ≤ X ∧
      0 < firstMoment X (window eta X)
        (combinedAggregateWeight (level δ X) (window eta X) k
          (smoothRemainder ell (smoothThreshold k) N).support
          (smoothDegree ell (smoothThreshold k))
          (smoothCoefficient ell (smoothThreshold k) N)) := by
  obtain ⟨k, ell, N, δ, hk, hell, hδ, hδq, hmass, hlead⟩ :=
    exists_positive_high_smooth_constants eta heta
  let q := smoothThreshold k
  let I := (smoothRemainder ell q N).support
  let degree := smoothDegree ell q
  let c := smoothCoefficient ell q N
  have hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i := by
    intro i hi
    exact smoothDegree_ge ell q i
  have hlim := tendsto_combined_firstMoment hBV eta δ heta hδ hδq k (by omega) I degree c hdegree
  have hmass_eq : combinedConstant k k I degree c = smoothMassConstant k ell q N :=
    combinedConstant_mass_eq_smooth k ell q N
  have hin_eq : combinedConstant k (k - 1) I degree c = smoothInsideConstant k ell q N :=
    combinedConstant_inside_eq_smooth k ell q N (by omega)
  rw [hmass_eq, hin_eq] at hlim
  have hlead' : 0 < (eta * smoothMassConstant k ell q N +
      (1 / 4 - δ) * (k : ℝ) * smoothInsideConstant k ell q N -
      smoothMassConstant k ell q N) / (k.factorial : ℝ) := by
    apply div_pos hlead
    exact_mod_cast Nat.factorial_pos k
  have hratio := hlim.eventually (Ioi_mem_nhds hlead')
  have hevent : ∀ᶠ X : ℕ in atTop,
      window eta X ≤ X ∧
      0 < firstMoment X (window eta X)
        (combinedAggregateWeight (level δ X) (window eta X) k I degree c) := by
    filter_upwards [eventually_window_le eta heta,
      eventually_combined_sizes eta δ heta hδq, hratio] with X hW hsize hr
    have hbase : 0 < combinedBase X (window eta X) (level δ X) k :=
      combinedBase_pos (by omega) hsize.2.1 hsize.2.2
    have hlog : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    exact ⟨hW, (div_pos_iff_of_pos_right (mul_pos hbase hlog)).mp hr⟩
  intro X₀
  obtain ⟨X, ⟨hW, hpos⟩, hX⟩ := (hevent.and (eventually_ge_atTop X₀)).exists
  exact ⟨X, k, ell, N, δ, hX, hW, hpos⟩

/-- The `C=0` cofinal inequality follows from the explicit maximal BV
hypothesis alone.  In particular, no unproved local divisor or intermediate
frequency estimate is assumed. -/
theorem small_gap_of_maximal_BV (hBV : GPYMaxBV) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε := by
  apply small_gap_of_cofinal_positive_moments
  intro eta heta X₀
  obtain ⟨X, k, ell, N, δ, hX, hW, hmoment⟩ :=
    cofinal_combined_positive_moments hBV eta heta X₀
  refine ⟨X, window eta X,
    combinedAggregateWeight (level δ X) (window eta X) k
      (smoothRemainder ell (smoothThreshold k) N).support
      (smoothDegree ell (smoothThreshold k))
      (smoothCoefficient ell (smoothThreshold k) N),
    hX, hW, ?_, ?_, hmoment⟩
  · exact Nat.floor_le (mul_nonneg heta.le (Real.log_natCast_nonneg X))
  · intro n _
    exact combinedAggregateWeight_nonneg _ _ _ _ _ _ _

/-- The same conclusion follows from power-level maximal BV. -/
theorem small_gap_of_power_level_BV (hBV : PowerLevelEndpointBV) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_maximal_BV (gpyMaxBV_of_powerLevelEndpointBV hBV)

/-- The verified Vaughan mean reduces the remaining input to the explicit
small-conductor Siegel--Walfisz proposition. -/
theorem small_gap_of_small_conductor_SW (hSW : SmallConductorSiegelWalfisz) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_power_level_BV (powerBV_of_SW hSW)

/-- The subsequential limit supplied by maximal BV is exactly zero. -/
theorem zero_subsequence_of_maximal_BV (hBV : GPYMaxBV) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_cofinal_small_gaps (small_gap_of_maximal_BV hBV)

/-- The same exact zero-limit conclusion under small-conductor SW. -/
theorem zero_subsequence_of_small_conductor_SW (hSW : SmallConductorSiegelWalfisz) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_cofinal_small_gaps (small_gap_of_small_conductor_SW hSW)

#print axioms combinedConstant_mass_eq_smooth
#print axioms combinedConstant_inside_eq_smooth
#print axioms cofinal_combined_positive_moments
#print axioms small_gap_of_maximal_BV
#print axioms small_gap_of_power_level_BV
#print axioms small_gap_of_small_conductor_SW
#print axioms zero_subsequence_of_maximal_BV
#print axioms zero_subsequence_of_small_conductor_SW
end GPY.CombinedSmallGaps
