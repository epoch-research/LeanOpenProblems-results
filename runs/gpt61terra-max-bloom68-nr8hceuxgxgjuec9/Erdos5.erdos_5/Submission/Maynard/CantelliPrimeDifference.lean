import Submission.Maynard.CantelliWitness
import Submission.Maynard.DifferenceGeometry

/-!
# Global prime-difference limits in 1,476 dimensions

The one-sided Cantelli witness also applies to the separated moving-tuple detector.
This improves the global finite-difference and bounded-multiple consequences
for normalized differences of arbitrary primes from 10,000 positions to
1,476 positions.  No claim of consecutiveness is made here.
-/

open Filter Finset Set Real
open scoped Topology BigOperators

set_option maxRecDepth 32768

namespace Maynard.CantelliPrimeDifference

open Maynard.MovingDetector Maynard.SeparatedLocal Maynard.GrowingWheel
open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.SmoothDilates
open Maynard.PrimeDifferenceLimits Maynard.GridGeometry Maynard.LimitGeometry
open Maynard.DifferenceGeometry Maynard.FullGapObstruction
open GPY.SelbergBridge GPY.ScaleBounds

/-- The general separated moving detector with the one-sided Cantelli test. -/
theorem eventually_moving_dhl_1476_2 (h : ℕ → Fin 1476 → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X)
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X))) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X),
      1 < (Finset.univ.filter (fun i : Fin 1476 => (n + h X i).Prime)).card := by
  obtain ⟨F, hF, hsupp, hscore⟩ := Maynard.CantelliWitness.exists_detector_witness
  have hscore' : ((1 : ℕ) : ℝ) * unitMass 1476 F <
      ((1 / 4 : ℝ) - 1 / 200) * ∑ i : Fin 1476, unitSliceJ 1475 F i := by
    simpa using hscore
  have h := eventually_moving_more_than_r_of_score 1475 1 (1 / 200 : ℝ)
    (by norm_num) (by norm_num) h (movingResidue h) hsep hshift
    (eventually_movingResidue_reduced h hadm) F hF hsupp hscore'
  filter_upwards [h] with X hX
  obtain ⟨n, hn, hres, hw, hc⟩ := hX
  exact ⟨n, hn, hc⟩

/-- Power-of-two dilates of factorial-multiple tuples have two prime entries
on every sufficiently large dyadic scale. -/
theorem eventually_twoDilate_dhl_1476_2 (a : Fin 1476 → ℕ)
    (hinj : Function.Injective a) (hmul : ∀ i, Nat.factorial 1476 ∣ a i)
    (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X),
      1 < (Finset.univ.filter
        (fun i : Fin 1476 => (n + a i * twoDilate b X).Prime)).card := by
  apply eventually_moving_dhl_1476_2 (fun X i => a i * twoDilate b X)
    (eventually_separates_dilates a hinj (twoDilate b) (eventually_twoDilate_support b))
    (eventually_dilates_le_scale a (twoDilate b) ((Real.log 2)⁻¹)
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (eventually_twoDilate_size b))
  filter_upwards [] with X
  exact dilates_admissible a hinj hmul (twoDilate_pos b X)

/-- Every 1,476-position factorial grid has a positive pair difference in
the limit set of normalized differences of two primes. -/
theorem grid_difference_mem (b : ℕ) (a : Fin 1476 → ℕ)
    (hmono : StrictMono a) (hmul : ∀ i, Nat.factorial 1476 ∣ a i) :
    ∃ i j : Fin 1476, i < j ∧
      ((a j : ℝ) - (a i : ℝ)) * gridStep b ∈ primeDifferenceLimitSet := by
  have hpair := (tendsto_tower.eventually
    (eventually_twoDilate_dhl_1476_2 a hmono.injective hmul b))
  have hevent : ∀ᶠ t : ℕ in atTop,
      ∃ ij : Fin 1476 × Fin 1476, ij.1 < ij.2 ∧ ∃ n : ℕ,
        tower t ≤ n ∧ n ≤ 2 * tower t ∧
        a ij.1 * twoDilate b (tower t) < a ij.2 * twoDilate b (tower t) ∧
        (n + a ij.1 * twoDilate b (tower t)).Prime ∧
        (n + a ij.2 * twoDilate b (tower t)).Prime := by
    filter_upwards [hpair] with t ht
    obtain ⟨n, hn, hc⟩ := ht
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hc
    have hpi := (Finset.mem_filter.mp hi).2
    have hpj := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · exact ⟨(i, j), hij', n, (Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2,
        Nat.mul_lt_mul_of_pos_right (hmono hij') (twoDilate_pos b _), hpi, hpj⟩
    · exact ⟨(j, i), hji', n, (Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2,
        Nat.mul_lt_mul_of_pos_right (hmono hji') (twoDilate_pos b _), hpj, hpi⟩
  obtain ⟨ij, hijfreq⟩ := Filter.frequently_exists.1 hevent.frequently
  obtain ⟨t, ht⟩ := hijfreq.exists
  have hij : ij.1 < ij.2 := ht.1
  have hfreq : ∃ᶠ t : ℕ in atTop, ∃ n : ℕ,
      tower t ≤ n ∧ n ≤ 2 * tower t ∧
      a ij.1 * twoDilate b (tower t) < a ij.2 * twoDilate b (tower t) ∧
      (n + a ij.1 * twoDilate b (tower t)).Prime ∧
      (n + a ij.2 * twoDilate b (tower t)).Prime := hijfreq.mono (fun _ h => h.2)
  have hratio (i : Fin 1476) : Tendsto (fun t : ℕ =>
      ((a i * twoDilate b (tower t) : ℕ) : ℝ) / Real.log (tower t : ℝ))
      atTop (𝓝 ((a i : ℝ) * gridStep b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio ht]
  have hsize : ∀ᶠ t : ℕ in atTop, a ij.1 * twoDilate b (tower t) ≤ tower t := by
    have h := eventually_dilates_le_scale a (twoDilate b) ((Real.log 2)⁻¹)
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (eventually_twoDilate_size b)
    exact (tendsto_tower.eventually h).mono (fun t ht => ht ij.1)
  have hmem := primeDifference_limit_of_moving_endpoints tendsto_tower (hratio ij.1)
    (hratio ij.2) hsize hfreq
  refine ⟨ij.1, ij.2, hij, ?_⟩
  simpa only [sub_mul] using hmem

/-- Local 1,476-position difference property in every fixed width. -/
theorem primeDifference_local_differences (a : ℝ) :
    LocalDifferenceProperty primeDifferenceLimitSet a 1476 := by
  apply local_differences_of_grid isClosed_primeDifferenceLimitSet le_rfl
  apply Filter.Eventually.of_forall
  intro b v hmono hmul hbound
  exact grid_difference_mem b v hmono hmul

/-- Global 1,476-position difference property, for arbitrary prime pairs. -/
theorem primeDifference_global_differences :
    GlobalDifferenceProperty primeDifferenceLimitSet 1476 :=
  global_of_all_local (by norm_num) primeDifference_local_differences

/-- Some one of the first 1,475 positive multiples of any given positive
real is a normalized prime-difference limit (not necessarily a prime-gap
limit). -/
theorem some_small_multiple_mem (r : ℝ) (hr : 0 < r) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 1476 ∧ (j : ℝ) * r ∈ primeDifferenceLimitSet :=
  some_small_multiple_mem_of_all_local (by norm_num) primeDifference_local_differences r hr

#print axioms eventually_moving_dhl_1476_2
#print axioms grid_difference_mem
#print axioms primeDifference_local_differences
#print axioms primeDifference_global_differences
#print axioms some_small_multiple_mem

end Maynard.CantelliPrimeDifference
