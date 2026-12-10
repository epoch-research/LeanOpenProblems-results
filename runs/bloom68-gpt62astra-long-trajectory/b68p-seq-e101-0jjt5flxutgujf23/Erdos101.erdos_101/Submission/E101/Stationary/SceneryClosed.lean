import Submission.E101.Stationary.SceneryTest

/-! # The one-sided closed sublevel test used by a majority fit

Include the countably many continuous scalar cutoffs of the local score in
the specified list. The indicator itself need not converge. In particular this
works for a closed fiber unit ball encoded by a measurable, fiber-continuous
penalty, without assuming that its boundary has zero mass.
-/
namespace E101.Stationary.Scenery
open MeasureTheory Filter Set Topology Function
noncomputable section

/-- One on `(-∞,t]`, tending to zero to its right. -/
def closedProbe (t : ℝ) (m : ℕ) (y : ℝ) := max 0 (1 - (m:ℝ) * max 0 (y-t))

@[fun_prop] theorem continuous_closedProbe (t : ℝ) (m : ℕ) : Continuous (closedProbe t m) := by
  unfold closedProbe; fun_prop

theorem closedProbe_mem (t : ℝ) (m : ℕ) (y : ℝ) : closedProbe t m y ∈ Icc 0 1 := by
  exact ⟨le_max_left .., max_le zero_le_one (sub_le_self _ (by positivity))⟩

/-- A lower bound (e.g. `3/4` on the unit window) survives for the **closed**
test. `ht` concerns only the named continuous cutoffs, not a moving equality
or even the indicator of this fixed sublevel set. -/
theorem closed_mass_of_probes {Z : Type*} [MeasurableSpace Z] (p : ℕ → Measure Z) [∀ n, IsFiniteMeasure (p n)]
    (r : Measure Z) [IsFiniteMeasure r] (u : Z → ℝ) (hu : Measurable u) (t : ℝ)
    (ht : ∀ m, Tendsto (fun n => ∫ z, closedProbe t m (u z) ∂p n) atTop (𝓝 (∫ z, closedProbe t m (u z) ∂r)))
    {a : ℝ} (ha : ∀ᶠ n in atTop, a ≤ (p n).real {z | u z ≤ t}) : a ≤ r.real {z | u z ≤ t} := by
  let S := {z | u z ≤ t}
  have hs : MeasurableSet S := measurableSet_le hu measurable_const
  let v m (z : Z) := closedProbe t m (u z)
  have hv m : Measurable (v m) := (continuous_closedProbe t m).measurable.comp hu
  have hb m z : ‖v m z‖ ≤ 1 := by rw [Real.norm_of_nonneg (closedProbe_mem ..).1]; exact (closedProbe_mem ..).2
  have hm m : a ≤ ∫ z, v m z ∂r := by
    apply ge_of_tendsto (ht m)
    filter_upwards [ha] with n hn
    apply hn.trans
    rw [← integral_indicator_one hs]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hs) ((integrable_const (1:ℝ)).mono' (hv m).aestronglyMeasurable (ae_of_all _ (hb m)))
    intro z
    by_cases hz : z ∈ S
    · have h : u z - t ≤ 0 := sub_nonpos.mpr hz
      simp only [indicator_of_mem hz, v, closedProbe, max_eq_left h, mul_zero, sub_zero, max_eq_right zero_le_one, le_refl]
    · simpa only [indicator_of_notMem hz] using (closedProbe_mem t m (u z)).1
  have hlim : Tendsto (fun m => ∫ z, v m z ∂r) atTop (𝓝 (∫ z, S.indicator 1 z ∂r)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun m => (hv m).aestronglyMeasurable) (integrable_const _) (fun m => ae_of_all _ (hb m))
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ S
    · have h : u z - t ≤ 0 := sub_nonpos.mpr hz
      simp [indicator_of_mem hz,v,closedProbe,max_eq_left h]
    · have h : 0 < u z - t := sub_pos.mpr (lt_of_not_ge hz)
      have he := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const h
      rw [indicator_of_notMem hz]; apply tendsto_const_nhds.congr'
      filter_upwards [he.eventually_ge_atTop 1] with m hm
      exact (max_eq_left (show 1 - (m:ℝ) * max 0 (u z-t) ≤ 0 by rw [max_eq_right h.le]; linarith)).symm
  rw [integral_indicator_one hs] at hlim
  exact ge_of_tendsto' hlim hm

end
end E101.Stationary.Scenery
