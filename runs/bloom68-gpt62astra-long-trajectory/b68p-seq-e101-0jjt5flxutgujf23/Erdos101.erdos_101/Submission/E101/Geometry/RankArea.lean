import Submission.E101.Geometry.RankAreaMiddle

/-!
# Area from two sites on a common middle quantile

* `WireBank.area_rankImage_ge_of_sites` and its integer version need the two sites
  to belong to the rectangle, not to be its corners. Their forward time order
  forces opposite rank order. Apply the corner theorem on the spanned rectangle.
* `WireBank.diam_sq_bound_of_middle` is a diameter/area estimate for the **spanned
  rectangle**. For a larger testing square, comparability of its diameter to
  the time span of a pair of sites is a separate geometric/combinatorial test.
* `WireBank.sum_diam_sq_le_of_time_witnesses` gives the squared-diameter bill for a
  finite family of children from the time-witness test alone.
* `WireBank.sum_timeSpan_sq_le_of_exposed` packs middle-quantile regions even when
  the whole images are not known to fit in the physical window. The local count
  version `card_mul_area_le_of_exposed_in_ball` permits arbitrary exposed pieces.
-/

namespace E101.WireBank
noncomputable section
open Set MeasureTheory

variable {n m k : ℕ} {lo hi lo' hi' cLo cHi : ℝ}
variable (P : WireBank n lo hi) (Q : WireBank m lo' hi') (gap : hi < lo') (C : WireBank k cLo cHi)

/-- As time increases along one middle rank, consecutive distinct common sites
    have strictly increasing slow and strictly decreasing fast addresses. -/
theorem opposite_ranks_of_middle {r r' : ℝ × ℝ} {u : ℝ}
    (hPC : hi < cLo) (hCQ : cHi < lo')
    (h : C.realY u (P.meetPoint Q gap r).1 = (P.meetPoint Q gap r).2)
    (h' : C.realY u (P.meetPoint Q gap r').1 = (P.meetPoint Q gap r').2)
    (ht : (P.meetPoint Q gap r).1 < (P.meetPoint Q gap r').1) : r.1 < r'.1 ∧ r'.2 < r.2 := by
  have hP := (P.realY_meetPoint_left Q gap r).trans h.symm
  have hQ := h.trans (P.realY_meetPoint_right Q gap r).symm
  have hsP := P.separation_after_contact C le_rfl hP ht.le
  have hsQ := C.separation_after_contact Q le_rfl hQ ht.le
  have heP := sub_pos.mp ((mul_pos (sub_pos.mpr hPC) (sub_pos.mpr ht)).trans_le hsP)
  have heQ := sub_pos.mp ((mul_pos (sub_pos.mpr hCQ) (sub_pos.mpr ht)).trans_le hsQ)
  exact ⟨(P.monotone_realY _).reflect_lt (heP.trans_eq (h'.trans (P.realY_meetPoint_left Q gap r').symm)),
    (Q.monotone_realY _).reflect_lt (((P.realY_meetPoint_right Q gap r').trans h'.symm).trans_lt heQ)⟩

/-- Any containing rank rectangle gets the area bill of the two sites. No
    hypothesis about the diameter of this larger rectangle is made. -/
theorem area_rankImage_ge_of_sites (R : RankRect) {r r' : ℝ × ℝ} (hr : r ∈ R.carrier)
    (hr' : r' ∈ R.carrier) (u : ℝ) {s : ℝ} (hs : 0 < s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi)
    (h : C.realY u (P.meetPoint Q gap r).1 = (P.meetPoint Q gap r).2)
    (h' : C.realY u (P.meetPoint Q gap r').1 = (P.meetPoint Q gap r').2)
    (ht : (P.meetPoint Q gap r).1 ≤ (P.meetPoint Q gap r').1) :
    s * ((P.meetPoint Q gap r').1 - (P.meetPoint Q gap r).1)^2 / 4 ≤ volume.real (P.rankImage Q gap R) := by
  rcases ht.eq_or_lt with he | ht
  · simp only [he, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
    exact ENNReal.toReal_nonneg
  · obtain ⟨hx, hy⟩ := P.opposite_ranks_of_middle Q gap C (sub_pos.mp (hs.trans_le hPC))
      (sub_pos.mp (hs.trans_le hCQ)) h h' ht
    let S : RankRect := ⟨r.1, r'.1, r'.2, r.2, hx.le, hy.le⟩
    have hsub : S.carrier ⊆ R.carrier := fun z hz =>
      ⟨⟨hr.1.1.trans hz.1.1, hz.1.2.trans hr'.1.2⟩, ⟨hr'.2.1.trans hz.2.1, hz.2.2.trans hr.2.2⟩⟩
    exact (P.area_rankImage_ge_of_middle Q gap C S u hs.le hPC hCQ ⟨h,h'⟩).trans
      (measureReal_mono (image_mono hsub) (P.volume_rankImage_lt_top Q gap R).ne)

/-- Direct test on actual site coordinates and three *integer order statistics*
    at each site. The third integer rank, not necessarily its physical label,
    is common to both. Within-port ties are allowed. -/
theorem area_rankImage_ge_of_integer_sites (R : RankRect) (i₀ i₁ : Fin (n+1))
    (j₀ j₁ : Fin (m+1)) (u : Fin (k+1))
    (hr₀ : ((i₀.val : ℝ), (j₀.val : ℝ)) ∈ R.carrier)
    (hr₁ : ((i₁.val : ℝ), (j₁.val : ℝ)) ∈ R.carrier)
    {s : ℝ} (hs : 0 < s) (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi)
    {z₀ z₁ : ℝ × ℝ} (h₀ : P.Y i₀ z₀.1 = z₀.2 ∧ Q.Y j₀ z₀.1 = z₀.2 ∧ C.Y u z₀.1 = z₀.2)
    (h₁ : P.Y i₁ z₁.1 = z₁.2 ∧ Q.Y j₁ z₁.1 = z₁.2 ∧ C.Y u z₁.1 = z₁.2) (ht : z₀.1 ≤ z₁.1) :
    s * (z₁.1 - z₀.1)^2 / 4 ≤ volume.real (P.rankImage Q gap R) := by
  have e₀ := (P.meetPoint_natCast_eq_iff Q gap i₀ j₀ z₀).2 ⟨h₀.1, h₀.2.1⟩
  have e₁ := (P.meetPoint_natCast_eq_iff Q gap i₁ j₁ z₁).2 ⟨h₁.1, h₁.2.1⟩
  have H := P.area_rankImage_ge_of_sites Q gap C R hr₀ hr₁ u.val hs hPC hCQ
  rw [e₀, e₁, realY_natCast, realY_natCast] at H
  exact H h₀.2.2 h₁.2.2 ht

/-- For an endpoint rectangle with a middle quantile, `s D² ≤ 16 K² area`,
    `K = max(1, |lo|, |hi'|)`. In particular the constant is uniform in arity. -/
theorem diam_sq_bound_of_middle (R : RankRect) (u : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi) (hC : P.ThroughCorners Q gap R (C.realY u)) :
    s * (Metric.diam (P.rankImage Q gap R))^2 ≤
      16 * (max 1 (max |lo| |hi'|))^2 * volume.real (P.rankImage Q gap R) := by
  let K := max 1 (max |lo| |hi'|)
  let T := P.timeSpan Q gap R
  calc
    _ ≤ s * (2 * (K*T))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ Metric.diam_nonneg (P.diam_rankImage_le Q gap R) 2) hs
    _ = (16 * K^2) * (s * T^2 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (P.area_rankImage_ge_of_middle Q gap C R u hs hPC hCQ hC)
      (by positivity)

/-- A finite bill for the squared time spans. Each rectangle can use its own
    middle rank. Only the exposed lower regions have to fit in `W`. -/
theorem sum_timeSpan_sq_le_of_exposed {ι : Type*} (F : Finset ι) (R : ι → RankRect) (u : ι → ℝ)
    (hd : (F : Set ι).PairwiseDisjoint fun i => interior (R i).carrier)
    {s : ℝ} (hs : 0 ≤ s) (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi)
    (hC : ∀ i ∈ F, P.ThroughCorners Q gap (R i) (C.realY (u i)))
    {W : Set (ℝ × ℝ)} (hw : ∀ i ∈ F, P.belowCurve Q gap (R i) (C.realY (u i)) ⊆ W)
    (hfin : volume W ≠ ⊤) : ∑ i ∈ F, s * (P.timeSpan Q gap (R i))^2 / 4 ≤ volume.real W := by
  refine (Finset.sum_le_sum (fun i hi => P.area_belowCurve_ge_of_middle Q gap C (R i) (u i)
    hs hPC hCQ (hC i hi))).trans ?_
  exact P.sum_area_exposed_le Q gap F R hd _
    (fun i _ => (P.measurableSet_belowCurve Q gap (R i) (C.continuous_realY_time _).measurable).nullMeasurableSet)
    (fun i hi => (P.belowCurve_subset_interior_of_middle Q gap C (R i) (u i) hs hPC hCQ
      (hC i hi)).trans interior_subset) hw hfin

/-- Area of a physical closed ball in the product metric, i.e. a sup-square. -/
theorem _root_.E101.RankArea.area_closedBall (o : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall o r) = (2*r)^2 := by
  obtain ⟨t,y⟩ := o
  rw [← closedBall_prod_same, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_closedBall hr, Real.volume_real_closedBall hr, sq]

/-- A parent image can pay at most four times its squared diameter in area. -/
theorem area_rankImage_le_sq_diam (R : RankRect) :
    volume.real (P.rankImage Q gap R) ≤ (2 * Metric.diam (P.rankImage Q gap R))^2 := by
  let o := P.meetPoint Q gap R.early
  have ho : o ∈ P.rankImage Q gap R := mem_image_of_mem _ R.early_mem
  have hsub : P.rankImage Q gap R ⊆ Metric.closedBall o (Metric.diam (P.rankImage Q gap R)) :=
    fun _ hz => Metric.dist_le_diam_of_mem (P.isCompact_rankImage Q gap R).isBounded hz ho
  exact (measureReal_mono hsub (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq
    (RankArea.area_closedBall o Metric.diam_nonneg)

/-- The finite squared-diameter bill, given *time witnesses*, not area or fatness
    hypotheses. In each child take two sites on one middle rank whose time gap
    is at least `b * diam(child image)`. Selection of such witnesses is separate. -/
theorem sum_diam_sq_le_of_time_witnesses {ι : Type*} (F : Finset ι) (R : ι → RankRect) (S : RankRect)
    (hd : (F : Set ι).PairwiseDisjoint fun i => interior (R i).carrier)
    (hin : ∀ i ∈ F, (R i).carrier ⊆ S.carrier)
    {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi)
    (witness : ∀ i ∈ F, ∃ r ∈ (R i).carrier, ∃ r' ∈ (R i).carrier, ∃ u : ℝ,
      C.realY u (P.meetPoint Q gap r).1 = (P.meetPoint Q gap r).2 ∧
      C.realY u (P.meetPoint Q gap r').1 = (P.meetPoint Q gap r').2 ∧
      b * Metric.diam (P.rankImage Q gap (R i)) ≤ (P.meetPoint Q gap r').1 - (P.meetPoint Q gap r).1) :
    (s*b^2/4) * ∑ i ∈ F, (Metric.diam (P.rankImage Q gap (R i)))^2 ≤
      (2 * Metric.diam (P.rankImage Q gap S))^2 := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans ((P.sum_area_rankImage_le Q gap F R hd S hin).trans
    (P.area_rankImage_le_sq_diam Q gap S))
  intro i hi
  obtain ⟨r, hr, r', hr', u, h, h', ht⟩ := witness i hi
  let D := Metric.diam (P.rankImage Q gap (R i))
  let T := (P.meetPoint Q gap r').1 - (P.meetPoint Q gap r).1
  have hnon : 0 ≤ b*D := mul_nonneg hb Metric.diam_nonneg
  calc
    _ = s*(b*D)^2/4 := by ring
    _ ≤ s*T^2/4 := by gcongr
    _ ≤ _ := P.area_rankImage_ge_of_sites Q gap C (R i) hr hr' u hs hPC hCQ h h'
      (sub_nonneg.mp (hnon.trans ht))

/-- Local occupancy bound. Each center in a radius-`r` ball supplies an area of
    at least `A` within distance `d` of itself, from its own rank rectangle.
    The centers need not be injective and the exposed sets need not contain them. -/
theorem card_mul_area_le_of_exposed_in_ball {ι : Type*} (F : Finset ι) (R : ι → RankRect)
    (hd : (F : Set ι).PairwiseDisjoint fun i => interior (R i).carrier)
    (E : ι → Set (ℝ × ℝ)) (hE : ∀ i ∈ F, NullMeasurableSet (E i) volume)
    (hin : ∀ i ∈ F, E i ⊆ P.rankImage Q gap (R i)) (p : ι → ℝ × ℝ)
    {o : ℝ × ℝ} {r d A : ℝ} (hr : 0 ≤ r) (hdist : 0 ≤ d)
    (hnear : ∀ i ∈ F, p i ∈ Metric.closedBall o r)
    (hexp : ∀ i ∈ F, E i ⊆ Metric.closedBall (p i) d)
    (harea : ∀ i ∈ F, A ≤ volume.real (E i)) : (F.card : ℝ) * A ≤ (2*(r+d))^2 := by
  have hwin (i : ι) (hi : i ∈ F) : E i ⊆ Metric.closedBall o (r+d) := by
    intro z hz
    exact (dist_triangle z (p i) o).trans (add_comm d r ▸ add_le_add (hexp i hi hz) (hnear i hi))
  have hpack := P.sum_area_exposed_le Q gap F R hd E hE hin hwin (isCompact_closedBall _ _).measure_lt_top.ne
  have hbill : (F.card : ℝ) * A ≤ volume.real (Metric.closedBall o (r+d)) :=
    (by simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum harea) : (F.card : ℝ) * A ≤ ∑ i ∈ F, volume.real (E i)) |>.trans hpack
  exact hbill.trans_eq (RankArea.area_closedBall o (add_nonneg hr hdist))

end
end E101.WireBank
