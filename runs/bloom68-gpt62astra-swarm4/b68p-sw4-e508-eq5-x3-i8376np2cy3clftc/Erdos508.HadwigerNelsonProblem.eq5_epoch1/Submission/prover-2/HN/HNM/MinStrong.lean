import Submission.HN.HNM.MinTest
import Submission.HN.HNM.MinAverage

/-! # Local weak-to-strong compactness from the two-step law

For `dₙ = (fₙ-f)1_B`, the translated two-step law tests `dₙ` at every center.
Self-adjointness identifies `‖K dₙ‖₂²` with the integral of `dₙ K²dₙ`.
There is an integrable dominator, `1_B`, independent of `n`.
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace HNM.Profiles
noncomputable section

structure Window where
  carrier : Set ℂ
  meas : MeasurableSet carrier
  finite : volume carrier ≠ ∞

namespace Window
variable (B : Window)

def mask (f : ℂ → ℝ) := B.carrier.indicator f

theorem meas_mask {f : ℂ → ℝ} (hf : Measurable f) : Measurable (B.mask f) := hf.indicator B.meas

theorem norm_mask {f : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C) (bf : ∀ x, ‖f x‖ ≤ C) (x : ℂ) : ‖B.mask f x‖ ≤ C := by
  by_cases hx : x ∈ B.carrier
  · simpa only [mask, indicator_of_mem hx] using bf x
  · simp [mask, hx, hC]

theorem int_mask {f : ℂ → ℝ} {C : ℝ} (hf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ C) : Integrable (B.mask f) := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict B.carrier) := isFiniteMeasure_restrict.2 B.finite
  exact (integrable_indicator_iff B.meas).2 (Integrable.of_bound hf.aestronglyMeasurable C (.of_forall bf))

theorem mem₂_mask {f : ℂ → ℝ} {C : ℝ} (hf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ C) : MemLp (B.mask f) 2 volume := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict B.carrier) := isFiniteMeasure_restrict.2 B.finite
  exact (memLp_indicator_iff_restrict B.meas).2 (MemLp.of_bound hf.aestronglyMeasurable C (.of_forall bf))

abbrev diff (a b : Coord) := B.mask (delta a b)

theorem norm_diff (a b : Coord) (x : ℂ) : ‖B.diff a b x‖ ≤ 1 := B.norm_mask zero_le_one (norm_delta a b) x

/-- Pointwise convergence is for **two**, not one, circle averages. -/
theorem avg_sq_point (S : CircleLaw) {a : ℕ → Coord} {b : Coord} (ha : Tendsto a atTop (𝓝 b)) (x : ℂ) :
    Tendsto (fun n => avg S (avg S (B.diff (a n) b)) x) atTop (𝓝 0) := by
  let ν := twoLaw S x
  have hi : Integrable (B.carrier.indicator (fun _ => (1 : ℝ))) ν := (integrable_const _).indicator B.meas
  have h := tendsto_test ha (twoLaw_ac S x) hi
  refine h.congr' (.of_forall fun n => ?_)
  change _ = avg S (avg S (B.mask (delta (a n) b))) x
  rw [avg_avg S (B.meas_mask (delta_meas (a n) b)) (B.norm_diff (a n) b)]
  simp only [← indicator_mul_left, one_mul, mask]

/-- The square of the full area `L²` norm of the averaged localized difference tends to zero. -/
theorem tendsto_integral_avg_sq (S : CircleLaw) {a : ℕ → Coord} {b : Coord} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => ∫ x, (avg S (B.diff (a n) b) x)^2) atTop (𝓝 0) := by
  let d (n : ℕ) := B.diff (a n) b
  have md (n) : Measurable (d n) := B.meas_mask (delta_meas _ _)
  have bd (n x) : ‖d n x‖ ≤ 1 := B.norm_diff _ _ _
  have id' (n) : Integrable (d n) := B.int_mask (delta_meas _ _) (norm_delta _ _)
  let G (n : ℕ) (x : ℂ) := d n x * avg S (avg S (d n)) x
  have mg (n) : Measurable (G n) := (md n).mul (avg_meas S (avg_meas S (md n)))
  have bkk (n x) : ‖avg S (avg S (d n)) x‖ ≤ 1 := norm_avg S (norm_avg S (bd n)) x
  have pt (x) : Tendsto (fun n => G n x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => ‖avg S (avg S (d n)) x‖)
    · intro n; dsimp only [G]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (bd n x)
    · simpa only [norm_zero] using (B.avg_sq_point S ha x).norm
  have bound_int : Integrable (B.mask (fun _ => (1 : ℝ))) := B.int_mask measurable_const (C := 1) (by simp)
  have hdom := tendsto_integral_of_dominated_convergence (F := G) (f := fun _ => (0 : ℝ)) _
    (fun n => (mg n).aestronglyMeasurable) bound_int (fun n => ?_) (.of_forall pt)
  · simp only [integral_zero] at hdom
    refine hdom.congr' (.of_forall fun n => ?_)
    simpa only [G, sq] using avg_symm S (md n) (avg_meas S (md n)) (id' n)
      (avg_integrable S (md n) (id' n)) (bd n) (norm_avg S (bd n))
  · filter_upwards with x
    by_cases hx : x ∈ B.carrier
    · dsimp only [G]; rw [norm_mul]; simp only [mask, indicator_of_mem hx]
      exact mul_le_one₀ (bd _ _) (norm_nonneg _) (bkk _ _)
    · simp [G, d, diff, mask, hx]

abbrev AreaL2 := Lp ℝ 2 (volume : Measure ℂ)

theorem avg_diff_mem₂ (S : CircleLaw) (a b : Coord) : MemLp (avg S (B.diff a b)) 2 volume := by
  have hm := avg_meas S (B.meas_mask (delta_meas a b))
  have hi := avg_integrable S (B.meas_mask (delta_meas a b)) (B.int_mask (delta_meas a b) (norm_delta a b))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  simpa only [sq] using hi.mul_bdd hm.aestronglyMeasurable (.of_forall (norm_avg S (B.norm_diff a b)))

def avgDiff (S : CircleLaw) (a b : Coord) : AreaL2 := (B.avg_diff_mem₂ S a b).toLp _

theorem tendsto_avgDiff_norm (S : CircleLaw) {a : ℕ → Coord} {b : Coord} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => ‖B.avgDiff S (a n) b‖) atTop (𝓝 0) := by
  have eqn (n) : ‖B.avgDiff S (a n) b‖ ^ 2 = ∫ x, (avg S (B.diff (a n) b) x)^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(B.avg_diff_mem₂ S (a n) b).coeFn_toLp] with x hx
    simp only [avgDiff, hx, Real.inner_apply, sq]
  simpa only [← eqn, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (B.tendsto_integral_avg_sq S ha).sqrt

end Window
end
end HNM.Profiles
