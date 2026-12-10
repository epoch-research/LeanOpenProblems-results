import Submission.HN.HNM.MinStrong

/-! # Continuity of the localized same-colour edge energy -/
open Set MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace HNM.Profiles.Window
noncomputable section
variable (B : Window)

abbrev cut (w : Coord) := B.mask w.field

theorem cut_meas (w : Coord) : Measurable (B.cut w) := B.meas_mask w.field_meas

theorem cut_int (w : Coord) : Integrable (B.cut w) := B.int_mask w.field_meas w.norm_field

theorem norm_cut (w : Coord) (x : ℂ) : ‖B.cut w x‖ ≤ 1 := B.norm_mask zero_le_one w.norm_field x

theorem cut_nonneg (w : Coord) (x : ℂ) : 0 ≤ B.cut w x := indicator_nonneg (fun y _ => w.field_nonneg y) x

theorem diff_eq (w v : Coord) : B.diff w v = fun x => B.cut w x - B.cut v x :=
  indicator_sub _ _ _

def energy (S : CircleLaw) (w : Coord) : ℝ := ∫ x, B.cut w x * avg S (B.cut w) x

private theorem cut_pair_tendsto (S : CircleLaw) {a : ℕ → Coord} {b : Coord} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => ∫ x, B.cut (a n) x * avg S (B.diff (a n) b) x) atTop (𝓝 0) := by
  let m (n) := B.mem₂_mask (a n).field_meas (a n).norm_field
  let V (n : ℕ) : AreaL2 := (m n).toLp _
  let one : AreaL2 := indicatorConstLp 2 B.meas B.finite (1 : ℝ)
  have bv (n) : ‖V n‖ ≤ ‖one‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(m n).coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := B.meas) (hμs := B.finite) (c := (1 : ℝ))] with x hx ho
    change ‖(m n).toLp _ x‖ ≤ ‖indicatorConstLp 2 B.meas B.finite (1 : ℝ) x‖
    rw [hx, ho]
    by_cases h : x ∈ B.carrier
    · simpa only [mask, indicator_of_mem h, norm_one] using (a n).norm_field x
    · simp only [mask, indicator_of_notMem h, le_refl]
  have pair (n) : ⟪V n, B.avgDiff S (a n) b⟫_ℝ = ∫ x, B.cut (a n) x * avg S (B.diff (a n) b) x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(m n).coeFn_toLp, (B.avg_diff_mem₂ S (a n) b).coeFn_toLp] with x hx hy
    simp only [V, avgDiff, hx, hy, Real.inner_apply, cut]
  apply squeeze_zero_norm (a := fun n => ‖one‖ * ‖B.avgDiff S (a n) b‖)
  · intro n
    rw [← pair]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (bv n) (norm_nonneg _))
  · simpa only [mul_zero] using (B.tendsto_avgDiff_norm S ha).const_mul ‖one‖

/-- Both endpoints are cut to `B`. The bilinear difference splits into a bounded times
strongly vanishing term, and a fixed `L¹` test against the profile difference. -/
theorem continuous_energy (S : CircleLaw) : Continuous (B.energy S) := by
  apply continuous_iff_seqContinuous.2
  intro a b ha
  have weak : Tendsto (fun n => ∫ x, B.diff (a n) b x * avg S (B.cut b) x) atTop (𝓝 0) := by
    have hv := B.int_mask (avg_meas S (B.cut_meas b)) (norm_avg S (B.norm_cut b))
    apply (tendsto_test ha (Measure.AbsolutelyContinuous.refl volume) hv).congr'
    filter_upwards with n; apply integral_congr_ae; filter_upwards with x
    by_cases h : x ∈ B.carrier <;> simp [diff, mask, h, mul_comm]
  have hsum := (B.cut_pair_tendsto S ha).add weak
  rw [zero_add] at hsum
  apply tendsto_sub_nhds_zero_iff.1
  refine hsum.congr' (.of_forall fun n => ?_)
  have int (c v : Coord) := (B.cut_int c).mul_bdd (avg_meas S (B.cut_meas v)).aestronglyMeasurable
    (.of_forall (norm_avg S (B.norm_cut v)))
  have int1 := (B.cut_int (a n)).mul_bdd (avg_meas S (B.meas_mask (delta_meas (a n) b))).aestronglyMeasurable
    (.of_forall (norm_avg S (B.norm_diff (a n) b)))
  have int2 := (B.int_mask (delta_meas (a n) b) (norm_delta (a n) b)).mul_bdd
    (avg_meas S (B.cut_meas b)).aestronglyMeasurable (.of_forall (norm_avg S (B.norm_cut b)))
  change (∫ x, _ * _ ) + (∫ x, _ * _) = B.energy S (a n) - B.energy S b
  rw [← integral_add int1 int2, energy, energy, ← integral_sub (int _ _) (int _ _)]
  apply integral_congr_ae; filter_upwards with x
  have hd : B.mask (delta (a n) b) = fun y => B.cut (a n) y - B.cut b y := B.diff_eq _ _
  rw [hd, avg_sub S (B.cut_meas _) (B.cut_meas _) (B.norm_cut _) (B.norm_cut _)]
  ring

end
end HNM.Profiles.Window
