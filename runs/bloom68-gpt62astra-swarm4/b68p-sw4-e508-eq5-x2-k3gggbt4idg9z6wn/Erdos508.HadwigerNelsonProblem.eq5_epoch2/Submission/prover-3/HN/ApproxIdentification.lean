import Submission.HN.ApproxProduct

/-! # Identification of circle limits by translating Fubini

Besides direct strong convergence by the Fourier estimate, this gives an independent
way to identify a strong limit returned by *any* local compactness argument. Only
bounded Borel tests on disks are needed, so moving the circle kernel onto the test
never requires the input functions to be integrable on the whole plane.
-/
namespace HN.Approx
open MeasureTheory Real Filter Set Metric Smoothing
open scoped ENNReal Topology

/-- Moving the circle onto a disk-supported test enlarges its support by at most `|r|`. -/
private theorem circ_indicator_zero {g : Plane → ℝ} {L r : ℝ} {x : Plane}
    (hx : x ∉ disk (L+|r|)) : circ ((disk L).indicator g) r x = 0 := by
  rw [circ_eq_angle]
  have he (t : ℝ) : x + circleMap 0 r t ∉ disk L := by
    intro h
    apply hx
    have hz : ‖x + circleMap 0 r t‖ ≤ L := by simpa using h
    change dist x 0 ≤ _
    rw [dist_zero_right]
    have h' := norm_sub_le (x + circleMap 0 r t) (circleMap 0 r t)
    rw [add_sub_cancel_right, norm_circleMap_zero] at h'
    linarith
  simp only [indicator_of_notMem (he _), integral_zero]

/-- Circle averages converge against each bounded Borel test on each bounded disk. This
statement uses the self-adjoint identity, not the Fourier multiplier or strong compactness. -/
theorem WeakLocal.test_circ {u : ℕ → Plane → ℝ} {v : Plane → ℝ} (hw : WeakLocal u v)
    (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, ‖u n x‖ ≤ 1)
    (hv : Measurable v) (hvb : ∀ x, ‖v x‖ ≤ 1)
    (L r : ℝ) {g : Plane → ℝ} (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1) :
    Tendsto (fun n ↦ ∫ x in disk L, g x * circ (u n) r x) atTop (𝓝 (∫ x in disk L, g x * circ v r x)) := by
  let G := (disk L).indicator g
  have hG : Measurable G := hg.indicator measurableSet_closedBall
  have hB (x : Plane) : ‖G x‖ ≤ 1 := by
    by_cases hx : x ∈ disk L
    · simpa only [G, indicator_of_mem hx] using hgb x
    · simp [G, hx]
  have hi : Integrable G := (integrable_indicator_iff measurableSet_closedBall).mpr
    (IntegrableOn.of_bound measure_closedBall_lt_top hg.aestronglyMeasurable 1 (.of_forall hgb))
  have hq (x : Plane) : ‖circ G r x‖ ≤ 1 := by
    rw [circ_eq_angle]
    simpa using norm_integral_le_of_norm_le_const (μ := angleMeasure)
      (f := fun t ↦ G (x + circleMap 0 r t)) (.of_forall fun _ ↦ hB _)
  have he (f : Plane → ℝ) (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
      (∫ x in disk L, g x * circ f r x) = ∫ x in disk (L + |r|), f x * circ G r x := by
    calc
      _ = ∫ x, G x * circ f r x := by
        rw [← integral_indicator measurableSet_closedBall]
        exact integral_congr_ae (.of_forall fun x ↦ indicator_mul_left _ _ _)
      _ = ∫ y, f y * circ G r y := circ_self_adjoint hm hG hb hi r
      _ = _ := by
        rw [← integral_indicator measurableSet_closedBall]
        apply integral_congr_ae
        refine .of_forall fun x ↦ ?_
        by_cases hx : x ∈ disk (L+|r|)
        · simp only [indicator_of_mem hx]
        · simp only [indicator_of_notMem hx, show circ G r x = 0 from circ_indicator_zero hx, mul_zero]
  simp only [fun n ↦ he (u n) (hu n) (hub n), he v hv hvb]
  exact hw _ _ (disk_L2_of_bound (measurable_circ hG r) hq _)

/-- If compactness was obtained independently (e.g. by local Rellich), the locally `L²`
strong limit `q` is necessarily `circ v r` almost everywhere. There is no boundedness or
global Borel representative assumption on `q`. -/
theorem WeakLocal.identify_circ_limit {u : ℕ → Plane → ℝ} {v q : Plane → ℝ} (hw : WeakLocal u v)
    (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, u n x ∈ Icc 0 1)
    (hv : Measurable v) (hvb : ∀ x, v x ∈ Icc 0 1) (r : ℝ)
    (hq : ∀ L : ℝ, MemLp q 2 (volume.restrict (disk L)))
    (hl : StrongLocalSq (fun n ↦ circ (u n) r) q) : q =ᵐ[volume] circ v r := by
  have hD (k : ℕ) : q =ᵐ[volume.restrict (disk (k:ℝ))] circ v r := by
    let μ := volume.restrict (disk (k:ℝ))
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    have hv' : MemLp (circ v r) 2 μ := disk_L2_of_bound (measurable_circ hv r)
      (fun x ↦ norm_le_one_of_unit (circ_unit_interval hvb r x)) _
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((hq k).integrable (by norm_num)) (hv'.integrable (by norm_num))
    intro s hs _
    let g := s.indicator (fun _ : Plane ↦ (1:ℝ))
    have hg : Measurable g := measurable_const.indicator hs
    have hg' (x : Plane) : ‖g x‖ ≤ 1 := by by_cases hx : x ∈ s <;> simp [g,hx]
    have hg₂ : MemLp g 2 μ := disk_L2_of_bound hg hg' _
    have hC n : MemLp (circ (u n) r) 2 μ := disk_L2_of_bound (measurable_circ (hu n) r)
      (fun x ↦ norm_le_one_of_unit (circ_unit_interval (hub n) r x)) _
    have hweak := hw.test_circ hu (fun n x ↦ norm_le_one_of_unit (hub n x)) hv
      (fun x ↦ norm_le_one_of_unit (hvb x)) k r hg hg'
    have hstrong := tendsto_integral_mul_error (fun _ ↦ hg₂) (fun _ ↦ hg')
      (fun n ↦ (hC n).sub (hq k)) (hl k)
    have hid (n : ℕ) : (∫ x, g x * circ (u n) r x ∂μ) - (∫ x, g x * q x ∂μ) =
        ∫ x, g x * (circ (u n) r x - q x) ∂μ := by
      rw [← integral_sub (f := fun x ↦ g x * circ (u n) r x) (g := fun x ↦ g x * q x)
        (hg₂.integrable_mul (hC n)) (hg₂.integrable_mul (hq k))]
      exact integral_congr_ae (.of_forall fun _ ↦ (mul_sub ..).symm)
    have hlim : Tendsto (fun n ↦ ∫ x, g x * (circ (u n) r x - q x) ∂μ) atTop
        (𝓝 ((∫ x, g x * circ v r x ∂μ) - (∫ x, g x * q x ∂μ))) := by
      apply (hweak.sub_const (∫ x, g x * q x ∂μ)).congr
      exact hid
    have eq := sub_eq_zero.mp (tendsto_nhds_unique hlim hstrong)
    have test (a : Plane → ℝ) : (∫ x, g x * a x ∂μ) = ∫ x in s, a x ∂μ := by
      rw [← integral_indicator hs]
      exact integral_congr_ae (.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [g,hx])
    simpa only [test] using eq.symm
  have h := (ae_restrict_iUnion_iff (μ := volume) (fun k : ℕ ↦ disk (k:ℝ)) (fun x ↦ q x = circ v r x)).mpr hD
  simp only [disk, iUnion_closedBall_nat, Measure.restrict_univ] at h
  exact h

end HN.Approx
