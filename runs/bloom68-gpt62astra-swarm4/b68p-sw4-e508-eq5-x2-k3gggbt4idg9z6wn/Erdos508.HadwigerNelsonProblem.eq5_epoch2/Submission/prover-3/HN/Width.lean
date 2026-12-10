import Submission.HN.DiskMass

/-! # Width of a preconnected mass superlevel set

Fix `e > 1`. Work first with an endpoint `p` in one small ball around `c`.
If the doubled ball meets `A` in positive area, choose a density point `y`
there. An excursion of distance `> e` from `p` crosses the unit circle about
`y`, by preconnectedness. The mass at the crossing is incompatible with the
mass tending to one at `y`. In the zero-area case the mass at `p` itself is
zero for small radii. A finite cover makes the radius uniform on the window.
-/

namespace HN

open Metric Set Filter MeasureTheory
open scoped Topology ENNReal

private theorem eventually_width_near {A : Set Plane} (hI : Independent A)
    (hm : NullMeasurableSet A volume) {d e η : ℝ} (hd : 0 < d) (hη : 0 < η)
    (hη₁ : 3 * η ≤ 1) (hηe : 3 * η ≤ e - 1) (c : Plane) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ K : Set Plane, IsPreconnected K →
      K ⊆ {z | d ≤ mass A z r} →
      ∀ p ∈ K, p ∈ ball c η → ∀ q ∈ K, dist p q ≤ e := by
  by_cases hzero : volume (A ∩ ball c (2 * η)) = 0
  · filter_upwards [(eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds] with r hr
    intro K _ hK p hp hpc q _
    have hsub : closedBall p r ⊆ ball c (2 * η) :=
      closedBall_subset_ball' (by linarith [mem_ball.mp hpc])
    have hz := measure_mono_null (inter_subset_inter_right A hsub) hzero
    have hz' : mass A p r = 0 := by simp [mass, measureReal_def, hz]
    have hdp : d ≤ mass A p r := hK hp
    linarith
  · obtain ⟨y, hy, hlim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hzero
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left (ae_tendsto_mass_one A))
    filter_upwards [hlim.eventually_const_lt (show 1 - d < 1 by linarith)] with r hyr
    intro K hpre hK p hp hpc q hq
    by_contra! heqp
    have hyp : dist y p < 3 * η := lt_of_le_of_lt (dist_triangle_right y p c)
      (by linarith [mem_ball.mp hy.2, mem_ball.mp hpc])
    have hlo : dist y p ≤ 1 := hyp.le.trans hη₁
    have hhi : 1 ≤ dist y q := by linarith [dist_triangle_left p q y]
    obtain ⟨x, hx, hx1⟩ := hpre.intermediate_value hp hq
      (f := fun z ↦ dist y z) (continuous_const.dist continuous_id).continuousOn
      (show (1 : ℝ) ∈ Icc (dist y p) (dist y q) from ⟨hlo, hhi⟩)
    have hsum := hI.mass_add_le_one hm hx1 r
    have hdx : d ≤ mass A x r := hK hx
    linarith

/-- Uniform small-radius width bound on a compact window. Neither closedness
nor path-connectedness of `K` is required. -/
theorem Independent.eventually_width_le {A X : Set Plane} (hI : Independent A)
    (hm : NullMeasurableSet A volume) (hX : IsCompact X) {d e : ℝ} (hd : 0 < d) (he : 1 < e) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ K : Set Plane, IsPreconnected K →
      K ⊆ X ∩ {z | d ≤ mass A z r} → ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ e := by
  let η := min 1 (e - 1) / 3
  have hη : 0 < η := div_pos (lt_min zero_lt_one (sub_pos.mpr he)) (by norm_num)
  have hη₁ : 3 * η ≤ 1 := by dsimp [η]; linarith [min_le_left (1 : ℝ) (e - 1)]
  have hηe : 3 * η ≤ e - 1 := by dsimp [η]; linarith [min_le_right (1 : ℝ) (e - 1)]
  obtain ⟨T, -, hT, hcover⟩ := hX.finite_cover_balls hη
  have hall := hT.eventually_all.mpr (fun c _ ↦ eventually_width_near hI hm hd hη hη₁ hηe c)
  filter_upwards [hall] with r hr
  intro K hpre hK p hp q hq
  obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.mp (hcover (hK hp).1)
  exact hr c hc K hpre (fun _ hz ↦ (hK hz).2) p hp hpc q hq

/-- Explicit cutoff form, valid also at the upper endpoint of the interval. -/
theorem Independent.exists_radius_width_le {A X : Set Plane} (hI : Independent A)
    (hm : NullMeasurableSet A volume) (hX : IsCompact X) {d e : ℝ} (hd : 0 < d) (he : 1 < e) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ K : Set Plane, IsPreconnected K →
      K ⊆ X ∩ {z | d ≤ mass A z r} → ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ e := by
  obtain ⟨R, hR, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hI.eventually_width_le hm hX hd he)
  exact ⟨R, hR, fun _ hr hrR ↦ h ⟨hr, hrR⟩⟩

/-- The width-two specialization. -/
theorem Independent.eventually_width_le_two {A X : Set Plane} (hI : Independent A)
    (hm : NullMeasurableSet A volume) (hX : IsCompact X) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ K : Set Plane, IsPreconnected K →
      K ⊆ X ∩ {z | d ≤ mass A z r} → ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ 2 :=
  hI.eventually_width_le hm hX hd (by norm_num)

end HN
