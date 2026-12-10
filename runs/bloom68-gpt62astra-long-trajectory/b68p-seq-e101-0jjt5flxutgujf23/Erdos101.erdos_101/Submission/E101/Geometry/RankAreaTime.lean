import Submission.E101.Geometry.RankAreaBasic

/-!
# Quantitative meeting-time bounds

The first disk estimate is for the whole spanned rectangle. The mixed-meeting
estimate at the end is different: a slow and a fast curve merely visit the
same disk, possibly at different times; their meeting is in a fixed enlargement.
-/

namespace E101.WireBank
noncomputable section
open Set

variable {n m : ℕ} {lo hi lo' hi' : ℝ} (P : WireBank n lo hi) (Q : WireBank m lo' hi')
variable (gap : hi < lo')

/-- Relative height after a known contact. -/
theorem separation_after_contact {x y a t s : ℝ} (hs : s ≤ lo' - hi)
    (he : P.realY x a = Q.realY y a) (ht : a ≤ t) :
    s * (t-a) ≤ Q.realY y t - P.realY x t := by
  have h := (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ht)).trans
    (P.realY_diff_secant Q x y ht).1
  simpa only [he, sub_self, sub_zero] using h

/-- Relative height before a known contact (the quantile order is reversed). -/
theorem separation_before_contact {x y b t s : ℝ} (hs : s ≤ lo' - hi)
    (he : P.realY x b = Q.realY y b) (ht : t ≤ b) :
    s * (b-t) ≤ P.realY x t - Q.realY y t := by
  have h := (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ht)).trans
    (P.realY_diff_secant Q x y ht).1
  simpa only [he, sub_self, zero_sub, neg_sub] using h

/-- Duration of the entire physical image of a rank rectangle. -/
def timeSpan (R : RankRect) : ℝ := (P.meetPoint Q gap R.late).1 - (P.meetPoint Q gap R.early).1

theorem timeSpan_nonneg (R : RankRect) : 0 ≤ P.timeSpan Q gap R :=
  sub_nonneg.mpr (P.early_le_late Q gap R)

theorem diam_rankImage_le (R : RankRect) : Metric.diam (P.rankImage Q gap R) ≤
    2 * (max 1 (max |lo| |hi'|) * P.timeSpan Q gap R) :=
  Metric.diam_le_of_subset_closedBall
    (mul_nonneg (le_max_of_le_left zero_le_one) (P.timeSpan_nonneg Q gap R))
    (P.rankImage_subset_closedBall Q gap R)

/-- The absolute time error at any reference time is controlled by the height
    discrepancy there, divided by the port gap. -/
theorem meetTime_dist_le (x y t : ℝ) : dist (P.meetTime Q gap x y) t ≤
    dist (P.realY x t) (Q.realY y t) / (lo' - hi) := by
  let a := P.meetTime Q gap x y
  have he : P.realY x a = Q.realY y a := P.realY_meetTime Q gap x y
  apply (le_div_iff₀ (sub_pos.mpr gap)).2
  change |a-t| * (lo'-hi) ≤ |P.realY x t - Q.realY y t|
  rw [mul_comm]
  rcases le_total t a with ht | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact (P.separation_before_contact Q le_rfl he ht).trans (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub, abs_sub_comm]
    exact (P.separation_after_contact Q le_rfl he ht).trans (le_abs_self _)

theorem dist_realY_le_of_speed (x : ℝ) {a b V d : ℝ} (hV : max |lo| |hi| ≤ V) (h : dist a b ≤ d) :
    dist (P.realY x a) (P.realY x b) ≤ V * d := by
  have H := (P.lipschitzWith_realY x).dist_le_mul_of_le h
  simp only [NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs] at H
  exact H.trans (mul_le_mul_of_nonneg_right hV (dist_nonneg.trans h))

/-- A quantile visiting a disk has controlled height at the center time. -/
theorem dist_realY_at_center (x : ℝ) {V d : ℝ} {z o : ℝ × ℝ}
    (hV : max |lo| |hi| ≤ V) (hz : z ∈ Metric.closedBall o d) (he : P.realY x z.1 = z.2) :
    dist (P.realY x o.1) o.2 ≤ (V+1)*d := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hz
  have ht : dist o.1 z.1 ≤ d := (dist_comm ..).trans_le hz.1
  calc
    _ ≤ dist (P.realY x o.1) (P.realY x z.1) + dist (P.realY x z.1) o.2 := dist_triangle ..
    _ ≤ V*d + d := add_le_add (P.dist_realY_le_of_speed x hV ht) (he ▸ hz.2)
    _ = _ := by ring

/-- Localize a mixed meeting using two **independent** visits to the original
    ball. All constants depend only on the speed bound and port gap. -/
theorem mixed_meetPoint_bounds (r : ℝ × ℝ) {V d : ℝ} {z z' o : ℝ × ℝ}
    (hP : max |lo| |hi| ≤ V) (hQ : max |lo'| |hi'| ≤ V)
    (hz : z ∈ Metric.closedBall o d) (hz' : z' ∈ Metric.closedBall o d)
    (he : P.realY r.1 z.1 = z.2) (he' : Q.realY r.2 z'.1 = z'.2) :
    let L := 2*(V+1)/(lo'-hi)
    let p := P.meetPoint Q gap r
    dist p.1 o.1 ≤ L*d ∧ p ∈ Metric.closedBall o (max L (V*L+(V+1)) * d) := by
  intro L p
  have a := P.dist_realY_at_center _ hP hz he
  have b := Q.dist_realY_at_center _ hQ hz' he'
  have H : dist (P.realY r.1 o.1) (Q.realY r.2 o.1) ≤ 2*(V+1)*d := calc
    _ ≤ dist (P.realY r.1 o.1) o.2 + dist o.2 (Q.realY r.2 o.1) := dist_triangle ..
    _ ≤ (V+1)*d + (V+1)*d := add_le_add a ((dist_comm ..).trans_le b)
    _ = _ := by ring
  have ht : dist p.1 o.1 ≤ L*d := calc
    _ ≤ _ := P.meetTime_dist_le Q gap r.1 r.2 o.1
    _ ≤ (2*(V+1)*d)/(lo'-hi) := div_le_div_of_nonneg_right H (sub_nonneg.mpr gap.le)
    _ = _ := by dsimp [L]; ring
  have hh : dist p.2 o.2 ≤ (V*L+(V+1))*d := calc
    _ ≤ dist p.2 (P.realY r.1 o.1) + dist (P.realY r.1 o.1) o.2 := dist_triangle ..
    _ ≤ V*(L*d) + (V+1)*d := add_le_add (P.dist_realY_le_of_speed _ hP ht) a
    _ = _ := by ring
  refine ⟨ht, ?_⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, max_mul_of_nonneg _ _ (dist_nonneg.trans hz)]
  exact max_le_max ht hh

end
end E101.WireBank
