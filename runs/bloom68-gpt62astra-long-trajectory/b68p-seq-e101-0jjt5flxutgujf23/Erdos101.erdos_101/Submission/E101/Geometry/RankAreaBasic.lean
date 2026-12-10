import Submission.E101.Geometry.Quantile

/-!
# Rank rectangles in the physical plane

The source coordinates of `WireBank.meetPoint` are the slow and fast **ranks**;
its target coordinates are **time** and **height**. No injectivity in rank is
assumed. In particular all results about closed rectangles allow tied heights,
zero side lengths, and the clamped rank extension used by `realY`.
-/

namespace E101

noncomputable section
open Set MeasureTheory

/-- A closed rectangle with slow index in `[xLo,xHi]` and fast index in `[yLo,yHi]`. -/
structure RankRect where
  xLo : ℝ
  xHi : ℝ
  yLo : ℝ
  yHi : ℝ
  hx : xLo ≤ xHi
  hy : yLo ≤ yHi

namespace RankRect

variable (R : RankRect)

def carrier : Set (ℝ × ℝ) := Icc R.xLo R.xHi ×ˢ Icc R.yLo R.yHi

theorem interior_carrier : interior R.carrier = Ioo R.xLo R.xHi ×ˢ Ioo R.yLo R.yHi := by
  rw [carrier, interior_prod_eq, interior_Icc, interior_Icc]

def early : ℝ × ℝ := (R.xLo, R.yHi)
def late : ℝ × ℝ := (R.xHi, R.yLo)

theorem early_mem : R.early ∈ R.carrier := ⟨⟨le_rfl, R.hx⟩, ⟨R.hy, le_rfl⟩⟩
theorem late_mem : R.late ∈ R.carrier := ⟨⟨R.hx, le_rfl⟩, ⟨le_rfl, R.hy⟩⟩

end RankRect

namespace WireBank

variable {n m : ℕ} {lo hi lo' hi' : ℝ} (P : WireBank n lo hi) (Q : WireBank m lo' hi')
variable (gap : hi < lo')

/-- The common point of the two real-rank quantiles. -/
def meetPoint (r : ℝ × ℝ) : ℝ × ℝ :=
  let t := P.meetTime Q gap r.1 r.2
  (t, P.realY r.1 t)

@[simp] theorem meetPoint_fst (r : ℝ × ℝ) : (P.meetPoint Q gap r).1 = P.meetTime Q gap r.1 r.2 := rfl

theorem realY_meetPoint_left (r : ℝ × ℝ) :
    P.realY r.1 (P.meetPoint Q gap r).1 = (P.meetPoint Q gap r).2 := rfl

theorem realY_meetPoint_right (r : ℝ × ℝ) :
    Q.realY r.2 (P.meetPoint Q gap r).1 = (P.meetPoint Q gap r).2 :=
  (P.realY_meetTime Q gap r.1 r.2).symm

/-- Test a physical point using both height equations (no choice of inverse rank). -/
theorem meetPoint_eq_iff (r z : ℝ × ℝ) : P.meetPoint Q gap r = z ↔
    P.realY r.1 z.1 = z.2 ∧ Q.realY r.2 z.1 = z.2 := by
  constructor
  · rintro rfl
    exact ⟨P.realY_meetPoint_left Q gap r, P.realY_meetPoint_right Q gap r⟩
  · rintro ⟨hP, hQ⟩
    have ht := (P.realY_eq_iff_eq_meetTime Q gap _ _ _).1 (hP.trans hQ.symm)
    exact Prod.ext ht.symm ((congrArg (P.realY r.1) ht.symm).trans hP)

/-- At integer addresses these are the sorted heights, not arbitrary labelled curves. -/
theorem meetPoint_natCast_eq_iff (i : Fin (n+1)) (j : Fin (m+1)) (z : ℝ × ℝ) :
    P.meetPoint Q gap (i.val, j.val) = z ↔ P.Y i z.1 = z.2 ∧ Q.Y j z.1 = z.2 := by
  simp only [meetPoint_eq_iff, realY_natCast]

theorem lt_meetTime_iff (x y t : ℝ) :
    t < P.meetTime Q gap x y ↔ Q.realY y t < P.realY x t := by
  simpa only [not_le] using not_congr (P.meetTime_le_iff Q gap x y t)

theorem meetTime_lt_iff (x y t : ℝ) :
    P.meetTime Q gap x y < t ↔ P.realY x t < Q.realY y t := by
  simpa only [not_le] using not_congr (P.le_meetTime_iff Q gap x y t)

/-- Inverse images of time half-lines are strict comparisons at a *fixed* time. -/
theorem continuous_meetTime : Continuous (fun r : ℝ × ℝ => P.meetTime Q gap r.1 r.2) := by
  apply OrderTopology.continuous_iff.mpr
  intro t
  have hP := (P.continuous_realY_rank t).comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hQ := (Q.continuous_realY_rank t).comp (continuous_snd (X := ℝ) (Y := ℝ))
  constructor
  · change IsOpen {r : ℝ × ℝ | t < P.meetTime Q gap r.1 r.2}
    simp only [lt_meetTime_iff]
    exact isOpen_lt hQ hP
  · change IsOpen {r : ℝ × ℝ | P.meetTime Q gap r.1 r.2 < t}
    simp only [meetTime_lt_iff]
    exact isOpen_lt hP hQ

theorem continuous_meetPoint : Continuous (P.meetPoint Q gap) := by
  have ht := P.continuous_meetTime Q gap
  have hp := (continuous_fst (X := ℝ) (Y := ℝ)).prodMk ht
  have hheight := P.continuous_realY.comp hp
  have h := ht.prodMk hheight
  exact h

/-- The physical band of a single bank. -/
def rankBand (u v : ℝ) : Set (ℝ × ℝ) := {z | z.2 ∈ Icc (P.realY u z.1) (P.realY v z.1)}

theorem isClosed_rankBand (u v : ℝ) : IsClosed (P.rankBand u v) :=
  (isClosed_le ((P.continuous_realY_time u).comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd ((P.continuous_realY_time v).comp continuous_fst))

/-- The physical image of the *whole* closed real-rank rectangle, not just the grid sites. -/
def rankImage (R : RankRect) : Set (ℝ × ℝ) := P.meetPoint Q gap '' R.carrier

theorem rankImage_eq_inter (R : RankRect) : P.rankImage Q gap R =
    P.rankBand R.xLo R.xHi ∩ Q.rankBand R.yLo R.yHi := by
  ext z
  constructor
  · rintro ⟨r, hr, e⟩
    obtain ⟨hP, hQ⟩ := (P.meetPoint_eq_iff Q gap r z).mp e
    exact ⟨⟨(P.monotone_realY z.1 hr.1.1).trans_eq hP, hP.ge.trans (P.monotone_realY z.1 hr.1.2)⟩,
      ⟨(Q.monotone_realY z.1 hr.2.1).trans_eq hQ, hQ.ge.trans (Q.monotone_realY z.1 hr.2.2)⟩⟩
  · rintro ⟨hzP, hzQ⟩
    change z.2 ∈ Icc (P.realY R.xLo z.1) (P.realY R.xHi z.1) at hzP
    change z.2 ∈ Icc (Q.realY R.yLo z.1) (Q.realY R.yHi z.1) at hzQ
    obtain ⟨x, hx, ex⟩ := (P.realY_image_Icc R.hx z.1).symm ▸ hzP
    obtain ⟨y, hy, ey⟩ := (Q.realY_image_Icc R.hy z.1).symm ▸ hzQ
    exact ⟨(x,y), ⟨hx, hy⟩, (P.meetPoint_eq_iff Q gap _ z).2 ⟨ex, ey⟩⟩

theorem isCompact_rankImage (R : RankRect) : IsCompact (P.rankImage Q gap R) :=
  (isCompact_Icc.prod isCompact_Icc).image (P.continuous_meetPoint Q gap)

theorem measurableSet_rankImage (R : RankRect) : MeasurableSet (P.rankImage Q gap R) :=
  (P.isCompact_rankImage Q gap R).measurableSet

theorem volume_rankImage_lt_top (R : RankRect) : volume (P.rankImage Q gap R) < ⊤ :=
  (P.isCompact_rankImage Q gap R).measure_lt_top

/-- Every physical slice is a (possibly empty) closed interval. -/
theorem slice_rankImage (R : RankRect) (t : ℝ) : Prod.mk t ⁻¹' P.rankImage Q gap R =
    Icc (max (P.realY R.xLo t) (Q.realY R.yLo t)) (min (P.realY R.xHi t) (Q.realY R.yHi t)) := by
  ext v
  rw [rankImage_eq_inter]
  change (_ ∧ _) ∧ (_ ∧ _) ↔ _ ∧ _
  simp only [max_le_iff, le_min_iff]
  tauto

/-- The time extrema are the `(xLo,yHi)` and `(xHi,yLo)` corners, and all intermediate
    times occur. This formula also holds for a collapsed rectangle. -/
theorem fst_image_rankImage (R : RankRect) : Prod.fst '' P.rankImage Q gap R =
    Icc (P.meetPoint Q gap R.early).1 (P.meetPoint Q gap R.late).1 := by
  ext t
  change (∃ z ∈ P.rankImage Q gap R, z.1 = t) ↔ _
  rw [show (∃ z ∈ P.rankImage Q gap R, z.1 = t) ↔ (Prod.mk t ⁻¹' P.rankImage Q gap R).Nonempty from
    ⟨by rintro ⟨⟨_, v⟩, h, rfl⟩; exact ⟨v, h⟩, fun ⟨v, h⟩ => ⟨(t,v), h, rfl⟩⟩,
    slice_rankImage, nonempty_Icc]
  change _ ↔ P.meetTime Q gap R.xLo R.yHi ≤ t ∧ t ≤ P.meetTime Q gap R.xHi R.yLo
  rw [meetTime_le_iff, le_meetTime_iff]
  simp only [max_le_iff, le_min_iff, P.monotone_realY t R.hx, Q.monotone_realY t R.hy,
    true_and, and_true]
  exact and_comm

theorem time_mem_of_mem_rankImage (R : RankRect) {z : ℝ × ℝ} (hz : z ∈ P.rankImage Q gap R) :
    z.1 ∈ Icc (P.meetPoint Q gap R.early).1 (P.meetPoint Q gap R.late).1 :=
  P.fst_image_rankImage Q gap R ▸ mem_image_of_mem Prod.fst hz

theorem early_le_late (R : RankRect) : (P.meetPoint Q gap R.early).1 ≤ (P.meetPoint Q gap R.late).1 :=
  (P.time_mem_of_mem_rankImage Q gap R (mem_image_of_mem _ R.late_mem)).1

/-- Viewed from the early corner, the entire physical rectangle lies between the
    extreme speed rays of the ports. No lower area bound for two banks is inferred. -/
theorem height_bounds_from_early (R : RankRect) {z : ℝ × ℝ} (hz : z ∈ P.rankImage Q gap R) :
    let e := P.meetPoint Q gap R.early
    lo * (z.1 - e.1) ≤ z.2 - e.2 ∧ z.2 - e.2 ≤ hi' * (z.1 - e.1) := by
  have ht := (P.time_mem_of_mem_rankImage Q gap R hz).1
  rw [rankImage_eq_inter] at hz
  have hP := (P.realY_secant R.xLo ht).1
  have hQ := (Q.realY_secant R.yHi ht).2
  have hPe := P.realY_meetPoint_left Q gap R.early
  have hQe := P.realY_meetPoint_right Q gap R.early
  change P.realY R.xLo _ = _ at hPe
  change Q.realY R.yHi _ = _ at hQe
  rw [hPe] at hP
  rw [hQe] at hQ
  exact ⟨hP.trans (sub_le_sub_right hz.1.1 _), (sub_le_sub_right hz.2.2 _).trans hQ⟩

/-- An explicit enclosing ball in the usual product (sup) metric on `ℝ × ℝ`. -/
theorem rankImage_subset_closedBall (R : RankRect) :
    let e := P.meetPoint Q gap R.early
    let l := P.meetPoint Q gap R.late
    P.rankImage Q gap R ⊆ Metric.closedBall e (max 1 (max |lo| |hi'|) * (l.1 - e.1)) := by
  intro e l z hz
  obtain ⟨ht, ht'⟩ := P.time_mem_of_mem_rankImage Q gap R hz
  have hdt : 0 ≤ z.1 - e.1 := sub_nonneg.mpr ht
  have hT : z.1 - e.1 ≤ l.1 - e.1 := sub_le_sub_right ht' _
  obtain ⟨hl, hu⟩ := P.height_bounds_from_early Q gap R hz
  have hv := abs_le_max_abs_abs hl hu
  change |z.2 - e.2| ≤ max |lo * (z.1 - e.1)| |hi' * (z.1 - e.1)| at hv
  rw [abs_mul, abs_mul, abs_of_nonneg hdt, ← max_mul_of_nonneg _ _ hdt] at hv
  let K := max 1 (max |lo| |hi'|)
  have hk : 1 ≤ K := le_max_left ..
  have hmul := mul_le_mul_of_nonneg_left hT (zero_le_one.trans hk)
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg hdt, max_le_iff]
  exact ⟨(le_mul_of_one_le_left hdt hk).trans hmul,
    hv.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 _) hdt).trans hmul)⟩

end WireBank
end
end E101
