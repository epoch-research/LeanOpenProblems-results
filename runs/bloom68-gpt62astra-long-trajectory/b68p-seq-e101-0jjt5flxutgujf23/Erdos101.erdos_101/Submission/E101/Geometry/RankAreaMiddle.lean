import Submission.E101.Geometry.RankAreaBoundary
import Submission.E101.Geometry.RankAreaTime

/-!
# The physical area supplied by a third (middle-speed) rank

For the two endpoint times `a ≤ b`, write `m(t) = min (t-a) (b-t)`.
The third quantile through the opposite corners is at least `s * m(t)` above
**both** lower walls and at least that far below both upper walls. We charge
only the region *below* the third quantile. Its Lebesgue area is at least
`s * (b-a)^2 / 4`. No derivative of the rank map, bound on multiplicity,
choice of named wires along a rank, or density assumption is used.
-/

namespace E101
noncomputable section
open Set MeasureTheory

namespace RankArea

/-- Integral of the two-sided time margin. -/
theorem integral_tent {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    (∫ t in Icc a b, s * min (t-a) (b-t)) = s * (b-a)^2 / 4 := by
  let c := (a+b)/2
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcb : c ≤ b := by dsimp [c]; linarith
  have hc : Continuous (fun t : ℝ => min (t-a) (b-t)) := by fun_prop
  have h₁ : (∫ t in a..c, min (t-a) (b-t)) = ∫ t in a..c, t-a := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hac] at ht
    exact min_eq_left (by linarith only [show t ≤ (a+b)/2 from ht.2])
  have h₂ : (∫ t in c..b, min (t-a) (b-t)) = ∫ t in c..b, b-t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hcb] at ht
    exact min_eq_right (by linarith only [show (a+b)/2 ≤ t from ht.1])
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a c) (hc.intervalIntegrable c b),
    h₁, h₂, intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) a,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) b, integral_id, integral_id]
  dsimp [c]
  ring

/-- Fubini in physical coordinates: pay the tent integral with the open vertical
    sections of a measurable region. The finite-volume conclusion implicit in the
    real-area statement follows from continuity on the compact time interval. -/
theorem area_regionBetween_ge_of_tent {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc a b, s * min (t-a) (b-t) ≤ g t - f t) :
    s * (b-a)^2 / 4 ≤ volume.real (regionBetween f g (Icc a b)) := by
  have hfg (t : ℝ) (ht : t ∈ Icc a b) : f t ≤ g t := sub_nonneg.mp
    ((mul_nonneg hs (le_min (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))).trans (h t ht))
  have hc : Continuous (fun t : ℝ => s * min (t-a) (b-t)) := by fun_prop
  have harea : s * (b-a)^2 / 4 ≤ ∫ t in Icc a b, (g - f) t := by
    rw [← integral_tent hab]
    exact setIntegral_mono_on hc.integrableOn_Icc (hg.integrableOn_Icc.sub hf.integrableOn_Icc)
      measurableSet_Icc h
  rw [Measure.real, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral hf.integrableOn_Icc hg.integrableOn_Icc measurableSet_Icc hfg,
    ENNReal.toReal_ofReal ((by positivity : 0 ≤ s * (b-a)^2 / 4).trans harea)]
  exact harea

end RankArea

namespace WireBank

variable {n m k : ℕ} {lo hi lo' hi' cLo cHi : ℝ}
variable (P : WireBank n lo hi) (Q : WireBank m lo' hi') (gap : hi < lo')

/-- The additional curve is incident to both *physical* time-extreme corners. -/
def ThroughCorners (R : RankRect) (f : ℝ → ℝ) : Prop :=
  f (P.meetPoint Q gap R.early).1 = (P.meetPoint Q gap R.early).2 ∧
  f (P.meetPoint Q gap R.late).1 = (P.meetPoint Q gap R.late).2

def lowerWall (R : RankRect) (t : ℝ) : ℝ := max (P.realY R.xLo t) (Q.realY R.yLo t)
def upperWall (R : RankRect) (t : ℝ) : ℝ := min (P.realY R.xHi t) (Q.realY R.yHi t)

theorem continuous_lowerWall (R : RankRect) : Continuous (P.lowerWall Q R) :=
  (P.continuous_realY_time _).max (Q.continuous_realY_time _)

/-- The exposed part strictly between the lower walls and the additional curve. -/
def belowCurve (R : RankRect) (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  regionBetween (P.lowerWall Q R) f (Icc (P.meetPoint Q gap R.early).1 (P.meetPoint Q gap R.late).1)

theorem measurableSet_belowCurve (R : RankRect) {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurableSet (P.belowCurve Q gap R f) :=
  measurableSet_regionBetween (P.continuous_lowerWall Q R).measurable hf measurableSet_Icc

variable (C : WireBank k cLo cHi)

/-- A fixed `C` rank has a tent-shaped clearance from both walls. Notice the
    pairing: the *lower* walls come from different endpoints, as do the upper ones. -/
theorem middle_slice_clearance (R : RankRect) (u : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi)
    (hC : P.ThroughCorners Q gap R (C.realY u)) {t : ℝ}
    (ht : t ∈ Icc (P.meetPoint Q gap R.early).1 (P.meetPoint Q gap R.late).1) :
    let w := s * min (t - (P.meetPoint Q gap R.early).1) ((P.meetPoint Q gap R.late).1 - t)
    w ≤ C.realY u t - P.lowerWall Q R t ∧ w ≤ P.upperWall Q R t - C.realY u t := by
  let e := P.meetPoint Q gap R.early
  let l := P.meetPoint Q gap R.late
  have hPe : P.realY R.xLo e.1 = C.realY u e.1 := (P.realY_meetPoint_left Q gap R.early).trans hC.1.symm
  have hQe : C.realY u e.1 = Q.realY R.yHi e.1 := hC.1.trans (P.realY_meetPoint_right Q gap R.early).symm
  have hPl : P.realY R.xHi l.1 = C.realY u l.1 := (P.realY_meetPoint_left Q gap R.late).trans hC.2.symm
  have hQl : C.realY u l.1 = Q.realY R.yLo l.1 := hC.2.trans (P.realY_meetPoint_right Q gap R.late).symm
  have ha := mul_le_mul_of_nonneg_left (min_le_left (t-e.1) (l.1-t)) hs
  have hb := mul_le_mul_of_nonneg_left (min_le_right (t-e.1) (l.1-t)) hs
  dsimp only
  rw [lowerWall, upperWall, ← min_sub_sub_left, ← min_sub_sub_right]
  exact ⟨le_min (ha.trans (P.separation_after_contact C hPC hPe ht.1))
                (hb.trans (C.separation_before_contact Q hCQ hQl ht.2)),
         le_min (hb.trans (P.separation_before_contact C hPC hPl ht.2))
                (ha.trans (C.separation_after_contact Q hCQ hQe ht.1))⟩

theorem belowCurve_subset_interior_of_middle (R : RankRect) (u : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi) (hC : P.ThroughCorners Q gap R (C.realY u)) :
    P.belowCurve Q gap R (C.realY u) ⊆ interior (P.rankImage Q gap R) := by
  rintro z ⟨ht, hlow, hhi⟩
  have h := (P.middle_slice_clearance Q gap C R u hs hPC hCQ hC ht).2
  have hu : C.realY u z.1 ≤ P.upperWall Q R z.1 := sub_nonneg.mp
    ((mul_nonneg hs (le_min (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))).trans h)
  apply (P.mem_interior_rankImage_iff Q gap R z).2
  exact ⟨⟨(le_max_left ..).trans_lt hlow, hhi.trans_le (hu.trans (min_le_left ..))⟩,
    ⟨(le_max_right ..).trans_lt hlow, hhi.trans_le (hu.trans (min_le_right ..))⟩⟩

/-- The lower half alone pays the `s/4` bound in physical Lebesgue area. -/
theorem area_belowCurve_ge_of_middle (R : RankRect) (u : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi) (hC : P.ThroughCorners Q gap R (C.realY u)) :
    s * (P.timeSpan Q gap R)^2 / 4 ≤ volume.real (P.belowCurve Q gap R (C.realY u)) :=
  RankArea.area_regionBetween_ge_of_tent (P.early_le_late Q gap R) hs
    (P.continuous_lowerWall Q R) (C.continuous_realY_time u)
    (fun _ ht => (P.middle_slice_clearance Q gap C R u hs hPC hCQ hC ht).1)

/-- Physical-area half of local fatness, for an endpoint rectangle. For strictly
    separated ports take `s = min (cLo-hi) (lo'-cHi) > 0`. -/
theorem area_rankImage_ge_of_middle (R : RankRect) (u : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi) (hC : P.ThroughCorners Q gap R (C.realY u)) :
    s * (P.timeSpan Q gap R)^2 / 4 ≤ volume.real (P.rankImage Q gap R) :=
  (P.area_belowCurve_ge_of_middle Q gap C R u hs hPC hCQ hC).trans <|
    measureReal_mono ((P.belowCurve_subset_interior_of_middle Q gap C R u hs hPC hCQ hC).trans
      interior_subset) (P.volume_rankImage_lt_top Q gap R).ne

end WireBank
end
end E101
