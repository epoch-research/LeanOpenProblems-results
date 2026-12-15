import Submission.SynchronizedGaps.PowerGrid

/-!
# Synchronization at arbitrary scales above the base tower

The grid construction only requires each scale to dominate the base tower
and does not require the scales to be powers of one another.  The scales
may even be much larger than the base tower.  All hypotheses and the
cofinal set of successful parameters are relative to the fixed family.
-/

open Filter Finset Real
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace SynchronizedGaps

open Maynard.GrowingWheel Maynard.SeparatedLocal Maynard.SmoothDilates
open Maynard.PrimeDifferenceLimits Maynard.WeightedPintz Maynard.SixthConsecutive
open GPY.ScaleBounds

/-- A family eventually above the tower has each member tending to infinity. -/
theorem dominating_scales_tendsto {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    ∀ s, Tendsto (f s) atTop atTop := by
  intro s
  apply Filter.tendsto_atTop_mono' _ _ tendsto_tower
  exact hdom.mono (fun _ ht => ht s)

/-- A short factorial grid dilated by the same power of two gives a common
actual raw gap at every scale of an arbitrary fixed finite dominating family.
The edge is selected by Ramsey and is not prescribed. -/
theorem dominating_grid_simultaneous {m r : ℕ} (a : Fin m → ℕ)
    (ha : StrictMono a) (hdiv : ∀ i, Nat.factorial 395 ∣ a i)
    (b : ℕ) (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ sixthWindow)
    (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (hm : budget 395 r ≤ m) :
    ∃ i j : Fin m, i < j ∧ ∃ᶠ t : ℕ in atTop, ∀ s : Fin r,
      GapAt (f s t) ((a j - a i) * twoDilate b (tower t)) := by
  let h : ℕ → Fin m → ℕ := fun t i => a i * twoDilate b (tower t)
  have hf : ∀ s, Tendsto (f s) atTop atTop := dominating_scales_tendsto f hdom
  have hmono : ∀ᶠ t : ℕ in atTop, StrictMono (h t) := by
    filter_upwards [] with t i j hij
    exact Nat.mul_lt_mul_of_pos_right (ha hij) (twoDilate_pos b (tower t))
  have hmul : ∀ᶠ t : ℕ in atTop, ∀ i, Nat.factorial 395 ∣ h t i := by
    filter_upwards [] with t i
    exact dvd_mul_of_dvd_left (hdiv i) _
  have hfixed : ∀ᶠ t : ℕ in atTop, ∀ s,
      SeparatesDifferences a (wheel (f s t)) := by
    apply Filter.eventually_all.mpr
    intro s
    have hh := eventually_separates_fixed a ha.injective (tuple_le_width a)
    exact (hf s).eventually hh
  have htwo : ∀ᶠ t : ℕ in atTop, ∀ s, 2 ∣ wheel (f s t) := by
    apply Filter.eventually_all.mpr
    intro s
    have hh : ∀ᶠ X : ℕ in atTop, 2 ∣ wheel X := by
      filter_upwards [tendsto_wheelDepth.eventually_ge_atTop 2] with X hX
      exact Nat.prime_two.dvd_primorial_iff.mpr hX
    exact (hf s).eventually hh
  have hsep : ∀ᶠ t : ℕ in atTop, ∀ s,
      SeparatesDifferences (h t) (wheel (f s t)) := by
    filter_upwards [hfixed, htwo] with t hf' htwo' s i j hij p hp hdist
    have hdist' : p ∣ Nat.dist (a i) (a j) * twoDilate b (tower t) := by
      simpa only [h, Nat.dist_mul_right] using hdist
    rcases hp.dvd_mul.mp hdist' with hfirst | hsecond
    · exact hf' s i j hij p hp hfirst
    · have heq : p = 2 := twoDilate_prime_dvd hp hsecond
      simpa only [heq] using htwo' s
  have hwidth : ∀ᶠ t : ℕ in atTop, ∀ s i,
      (h t i : ℝ) ≤ sixthWindow * Real.log (f s t : ℝ) := by
    filter_upwards [eventually_ge_atTop b, tendsto_tower.eventually_ge_atTop 2, hdom]
      with t htb ht2 ht s i
    have hlog : 0 < Real.log (tower t : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < tower t by omega))
    have hratio : (h t i : ℝ) / Real.log (tower t : ℝ) =
        (a i : ℝ) * gridStep b := by
      dsimp [h]
      rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio htb]
    have hshort : (h t i : ℝ) ≤ sixthWindow * Real.log (tower t : ℝ) := by
      apply (div_le_iff₀ hlog).mp
      rw [hratio]
      exact hgrid i
    have hlogle : Real.log (tower t : ℝ) ≤ Real.log (f s t : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast (show 0 < tower t by omega))
      exact_mod_cast ht s
    exact hshort.trans (mul_le_mul_of_nonneg_left hlogle sixthWindow_pos.le)
  have hsize : ∀ᶠ t : ℕ in atTop, ∀ s i, h t i ≤ f s t := by
    have hh := eventually_dilates_le_scale a (twoDilate b) ((Real.log 2)⁻¹)
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (eventually_twoDilate_size b)
    filter_upwards [tendsto_tower.eventually hh, hdom] with t ht hbase s i
    exact (ht i).trans (hbase s)
  obtain ⟨i, j, hij, hevent⟩ :=
    moving_fixed_pair_simultaneous h f hm hf hmono hmul hsep hwidth hsize
  refine ⟨i, j, hij, ?_⟩
  apply hevent.mono
  intro t ht s
  have heq : h t j - h t i = (a j - a i) * twoDilate b (tower t) := by
    dsimp [h]
    rw [Nat.mul_sub_right_distrib]
  simpa only [heq] using ht s

#print axioms dominating_scales_tendsto
#print axioms dominating_grid_simultaneous

end SynchronizedGaps
