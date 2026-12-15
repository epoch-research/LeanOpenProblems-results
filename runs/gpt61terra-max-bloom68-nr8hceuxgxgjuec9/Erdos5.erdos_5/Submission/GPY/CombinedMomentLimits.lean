import Submission.GPY.CombinedMomentErrors

/-!
# Moment limits for finite highly smoothed GPY weights

The local mixed Euler-product estimates and Gallagher's averaging theorem are
unconditional.  Combining them with the elementary mass remainder and the
prime-progression remainder gives the three actual moments.  The latter two
use the explicitly stated maximal Bombieri--Vinogradov hypothesis.
-/

open Filter Real Finset
open scoped Topology BigOperators
set_option maxHeartbeats 9000000
namespace GPY.CombinedMomentLimits
open GPY.Bridge GPY.Detector GPY.MomentComponents GPY.LocalUniformInput
open GPY.GallagherAddShift GPY.BVQuantitative GPY.CombinedLocal
open GPY.CombinedPointMeans GPY.CombinedMoments GPY.CombinedLocalScaling
open GPY.CombinedMomentErrors GPY.HighSmoothTail

/-- Eventually the window, level and ambient interval have the required size. -/
theorem eventually_combined_sizes (eta δ : ℝ) (heta : 0 < eta) (hδq : δ < 1 / 4) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ X ∧ 0 < window eta X ∧ 2 ≤ level δ X := by
  filter_upwards [eventually_ge_atTop 2, (tendsto_window_atTop eta heta).eventually_ge_atTop 1,
    (tendsto_level_atTop δ hδq).eventually_ge_atTop 2] with X hX hH hR
  exact ⟨hX, by omega, hR⟩

/-- The actual combined unweighted mass has the mixed local constant. -/
theorem tendsto_combinedMass (eta δ : ℝ) (heta : 0 < eta)
    (hδ : 0 ≤ δ) (hδq : δ < 1 / 4) (k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i) :
    Tendsto (fun X : ℕ =>
      combinedMass X (window eta X) (level δ X) k I degree c /
        combinedBase X (window eta X) (level δ X) k) atTop
      (𝓝 (combinedConstant k k I degree c / (k.factorial : ℝ))) := by
  have he := tendsto_combined_mass_error eta δ heta hδ hδq k I degree c
  have hp := tendsto_combinedPointMassMean eta δ heta hδq k I degree c hdegree
  have hlim := he.add hp
  simp only [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_combined_sizes eta δ heta hδq] with X hX
  rw [← combinedLocalMass_div_base X (window eta X) (level δ X) k I degree c
    (by omega) hX.2.1 hX.2.2]
  ring

/-- Under maximal BV the actual inside-shift prime moment has its mixed
local constant. -/
theorem tendsto_combinedInside (hBV : GPYMaxBV) (eta δ : ℝ) (heta : 0 < eta)
    (hδ : 0 < δ) (hδq : δ < 1 / 4) (k : ℕ) (hk : 0 < k) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i) :
    Tendsto (fun X : ℕ =>
      combinedInside X (window eta X) (level δ X) k I degree c /
        (combinedBase X (window eta X) (level δ X) k * Real.log (level δ X : ℝ))) atTop
      (𝓝 (((k : ℝ) * combinedConstant k (k - 1) I degree c) / (k.factorial : ℝ))) := by
  have he := (tendsto_combined_prime_errors hBV eta δ heta hδ hδq k I degree c).1
  have hp := tendsto_combinedPointInsideMean eta δ heta hδq k I degree c hdegree
  have hlim := he.add hp
  simp only [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_combined_sizes eta δ heta hδq] with X hX
  rw [← combinedLocalInside_div_base X (window eta X) (level δ X) k I degree c
    (by omega) hX.2.1 hX.2.2 hk]
  ring

/-- Under maximal BV the outside-shift moment contributes a further window
factor, the term which makes the limiting gap zero rather than merely finite. -/
theorem tendsto_combinedOutside (hBV : GPYMaxBV) (eta δ : ℝ) (heta : 0 < eta)
    (hδ : 0 < δ) (hδq : δ < 1 / 4) (k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i) :
    Tendsto (fun X : ℕ =>
      combinedOutside X (window eta X) (level δ X) k I degree c /
        (combinedBase X (window eta X) (level δ X) k * (window eta X : ℝ))) atTop
      (𝓝 (combinedConstant k k I degree c / (k.factorial : ℝ))) := by
  have he := (tendsto_combined_prime_errors hBV eta δ heta hδ hδq k I degree c).2
  have hp := tendsto_combinedPointOutsideMean eta δ heta hδq k I degree c hdegree
  have hlim := he.add hp
  simp only [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_combined_sizes eta δ heta hδq] with X hX
  rw [← combinedLocalOutside_div_base X (window eta X) (level δ X) k I degree c
    (by omega) hX.2.1 hX.2.2]
  ring

/-- The precise first-moment asymptotic for a fixed finite high-smoothing
combination.  The positive `eta` term comes from shifts outside the tuple. -/
theorem tendsto_combined_firstMoment (hBV : GPYMaxBV) (eta δ : ℝ) (heta : 0 < eta)
    (hδ : 0 < δ) (hδq : δ < 1 / 4) (k : ℕ) (hk : 0 < k) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i) :
    Tendsto (fun X : ℕ =>
      firstMoment X (window eta X)
        (GPY.MixedCombination.combinedAggregateWeight (level δ X) (window eta X) k I degree c) /
        (combinedBase X (window eta X) (level δ X) k * Real.log (X : ℝ))) atTop
      (𝓝 ((eta * combinedConstant k k I degree c +
        (1 / 4 - δ) * (k : ℝ) * combinedConstant k (k - 1) I degree c -
        combinedConstant k k I degree c) / (k.factorial : ℝ))) := by
  have hm := tendsto_combinedMass eta δ heta hδ.le hδq k I degree c hdegree
  have hi := tendsto_combinedInside hBV eta δ heta hδ hδq k hk I degree c hdegree
  have ho := tendsto_combinedOutside hBV eta δ heta hδ hδq k I degree c hdegree
  have hr := tendsto_level_log_ratio δ hδq
  have hh := tendsto_window_ratio eta heta
  have hl := tendsto_log_three_ratio
  have hlim := (hi.mul hr).add (ho.mul hh) |>.sub (hm.mul hl)
  have htarget : Tendsto (fun X : ℕ =>
      (combinedInside X (window eta X) (level δ X) k I degree c /
        (combinedBase X (window eta X) (level δ X) k * Real.log (level δ X : ℝ))) *
          (Real.log (level δ X : ℝ) / Real.log (X : ℝ)) +
      (combinedOutside X (window eta X) (level δ X) k I degree c /
        (combinedBase X (window eta X) (level δ X) k * (window eta X : ℝ))) *
          ((window eta X : ℝ) / Real.log (X : ℝ)) -
      (combinedMass X (window eta X) (level δ X) k I degree c /
        combinedBase X (window eta X) (level δ X) k) *
          (Real.log (3 * (X : ℝ)) / Real.log (X : ℝ))) atTop
      (𝓝 ((eta * combinedConstant k k I degree c +
        (1 / 4 - δ) * (k : ℝ) * combinedConstant k (k - 1) I degree c -
        combinedConstant k k I degree c) / (k.factorial : ℝ))) := by
    convert hlim using 1 <;> ring
  apply htarget.congr'
  filter_upwards [eventually_combined_sizes eta δ heta hδq] with X hX
  have hH0 : (window eta X : ℝ) ≠ 0 := by exact_mod_cast hX.2.1.ne'
  have hlogX0 : Real.log (X : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  have hlogR0 : Real.log (level δ X : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < level δ X by omega)))
  have hbase0 : combinedBase X (window eta X) (level δ X) k ≠ 0 :=
    ne_of_gt (combinedBase_pos (by omega) hX.2.1 hX.2.2)
  rw [combined_firstMoment_eq_components]
  field_simp

#print axioms eventually_combined_sizes
#print axioms tendsto_combinedMass
#print axioms tendsto_combinedInside
#print axioms tendsto_combinedOutside
#print axioms tendsto_combined_firstMoment
end GPY.CombinedMomentLimits
