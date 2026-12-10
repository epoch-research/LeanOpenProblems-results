import Submission.E101.Stationary.BoxMean

/-! # Rational area windows and stability under rounding and microscopic translates -/
namespace E101.Stationary.Scenery
open MeasureTheory Filter Set Topology Function
open scoped ENNReal
noncomputable section
abbrev Plane := ℝ × ℝ
abbrev Site := ℤ × ℤ

/-- Positive-length half-open intervals, including intervals with negative endpoints. -/
abbrev Interval := {u : ℚ × ℚ // u.1 < u.2}
abbrev Window := Interval × Interval

def rect (a b c d : ℝ) : Set Plane := Ico a b ×ˢ Ico c d

def Window.region (W : Window) : Set Plane := rect W.1.1.1 W.1.1.2 W.2.1.1 W.2.1.2

/-- Ceiling at *both* ends implements the half-open convention at any real scale. -/
def startAt (a : ℚ) (R : ℝ) : ℤ := ⌈R * (a:ℝ)⌉
def sideAt (a b : ℚ) (R : ℝ) : ℕ := (startAt b R - startAt a R).toNat

theorem tendsto_sideAt (I : Interval) : Tendsto (sideAt I.1.1 I.1.2) atTop atTop := by
  have hab : (I.1.1:ℝ) < I.1.2 := by exact_mod_cast I.2
  have hg := (tendsto_id (α := ℝ) (x := atTop)).atTop_mul_const (sub_pos.mpr hab)
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hg.eventually_ge_atTop ((k:ℝ)+1)] with R hR
  have hr : (k:ℝ) ≤ (startAt I.1.2 R : ℝ) - (startAt I.1.1 R : ℝ) := by
    dsimp only [id_eq] at hR; unfold startAt
    nlinarith [Int.le_ceil (R * (I.1.2:ℝ)), Int.ceil_lt_add_one (R * (I.1.1:ℝ))]
  have hz : (k:ℤ) ≤ startAt I.1.2 R - startAt I.1.1 R := by exact_mod_cast hr
  unfold sideAt; omega

def Window.start (W : Window) (R : ℝ) : Site := (startAt W.1.1.1 R, startAt W.2.1.1 R)
def Window.width (W : Window) (R : ℝ) := sideAt W.1.1.1 W.1.1.2 R
def Window.height (W : Window) (R : ℝ) := sideAt W.2.1.1 W.2.1.2 R

theorem measurableSet_rect (a b c d : ℝ) : MeasurableSet (rect a b c d) := measurableSet_Ico.prod measurableSet_Ico

theorem volume_rect (a b c d : ℝ) : volume (rect a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]

theorem finite_rect (a b c d : ℝ) : volume (rect a b c d) < ∞ := by
  rw [volume_rect]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem real_rect (a b c d : ℝ) : volume.real (rect a b c d) = max (b-a) 0 * max (d-c) 0 := by
  rw [measureReal_def, volume_rect, ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']

instance (W : Window) : IsFiniteMeasure ((volume : Measure Plane).restrict W.region) :=
  isFiniteMeasure_restrict.mpr (finite_rect ..).ne

theorem start_add_side (I : Interval) {R : ℝ} (hR : 0 ≤ R) : startAt I.1.1 R + (sideAt I.1.1 I.1.2 R : ℤ) = startAt I.1.2 R := by
  have h : startAt I.1.1 R ≤ startAt I.1.2 R := Int.ceil_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.le) hR)
  simp only [sideAt, Int.toNat_of_nonneg (sub_nonneg.mpr h), add_sub_cancel]

/-- The shifted cell edges, in macroscopic coordinates. -/
def edge (a : ℚ) (g : ℤ) (R : ℝ) : ℝ := ((startAt a R + g : ℤ) : ℝ) / R

def Window.rounded (W : Window) (g : Site) (R : ℝ) : Set Plane :=
  rect (edge W.1.1.1 g.1 R) (edge W.1.1.2 g.1 R) (edge W.2.1.1 g.2 R) (edge W.2.1.2 g.2 R)

theorem tendsto_edge (a : ℚ) (g : ℤ) : Tendsto (edge a g) atTop (𝓝 (a : ℝ)) := by
  have hu := tendsto_const_nhds.div_atTop (a := (g:ℝ)) (tendsto_id (x := atTop))
  have hv := tendsto_const_nhds.div_atTop (a := (g:ℝ)+1) (tendsto_id (x := atTop))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℝ => (a:ℝ) + g/n)
    (h := fun n : ℝ => (a:ℝ) + ((g:ℝ)+1)/n) (by simpa using tendsto_const_nhds.add hu)
    (by simpa using tendsto_const_nhds.add hv)
  all_goals filter_upwards [eventually_gt_atTop 0] with n hn
  · have h := Int.le_ceil (n*(a:ℝ)); dsimp [edge,startAt]; push_cast; field_simp; rw [mul_comm n (a:ℝ)] at h; linarith
  · have h := Int.ceil_lt_add_one (n*(a:ℝ)); dsimp [edge,startAt]; push_cast; field_simp; linarith

private theorem volume_lim {a b c d : ℝ → ℝ} {A B C D : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C)) (hd : Tendsto d atTop (𝓝 D)) :
    Tendsto (fun n => volume.real (rect (a n) (b n) (c n) (d n))) atTop (𝓝 (volume.real (rect A B C D))) := by
  simpa only [real_rect] using ((hb.sub ha).max tendsto_const_nhds).mul ((hd.sub hc).max tendsto_const_nhds)

theorem tendsto_real_rounded (W : Window) (g : Site) : Tendsto (fun n => volume.real (W.rounded g n)) atTop (𝓝 (volume.real W.region)) :=
  volume_lim (tendsto_edge ..) (tendsto_edge ..) (tendsto_edge ..) (tendsto_edge ..)

private theorem rect_inter (a b c d A B C D : ℝ) : rect a b c d ∩ rect A B C D =
    rect (max a A) (min b B) (max c C) (min d D) := by simp only [rect, prod_inter_prod, Ico_inter_Ico]

private theorem tendsto_real_inter (W : Window) (g : Site) :
    Tendsto (fun n => volume.real (W.rounded g n ∩ W.region)) atTop (𝓝 (volume.real W.region)) := by
  simp only [Window.rounded, Window.region, rect_inter]
  simpa only [max_self, min_self] using volume_lim ((tendsto_edge W.1.1.1 g.1).max (tendsto_const_nhds (x := (W.1.1.1 : ℝ))))
    ((tendsto_edge W.1.1.2 g.1).min (tendsto_const_nhds (x := (W.1.1.2 : ℝ))))
    ((tendsto_edge W.2.1.1 g.2).max (tendsto_const_nhds (x := (W.2.1.1 : ℝ))))
    ((tendsto_edge W.2.1.2 g.2).min (tendsto_const_nhds (x := (W.2.1.2 : ℝ))))

/-- The integrand may vary arbitrarily with the scale. Only a common bound
is used to discard the thin boundary. Unbounded microscopic tests will instead
be approximated *on the actual empirical measures*. -/
theorem tendsto_rounded_defect (W : Window) (g : Site) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (u : ℕ → Plane → ℝ) (hu : ∀ n, Measurable (u n)) {M : ℝ} (hM : ∀ n q, ‖u n q‖ ≤ M) :
    Tendsto (fun n => (∫ q in W.rounded g (R n), u n q) - ∫ q in W.region, u n q) atTop (𝓝 0) := by
  let S n := W.rounded g (R n); let T := W.region
  have h₁ := (tendsto_real_rounded W g).comp hR
  have h₂ := (tendsto_real_inter W g).comp hR
  have lim : Tendsto (fun n => M * ((volume.real (S n) - volume.real (S n ∩ T)) +
      (volume.real T - volume.real (S n ∩ T)))) atTop (𝓝 0) := by
    simpa only [S,T,comp_apply,sub_self, add_zero, mul_zero] using ((h₁.sub h₂).add ((tendsto_const_nhds (x := volume.real W.region)).sub h₂)).const_mul M
  refine squeeze_zero_norm (fun n => ?_) lim
  have hs : volume (S n) < ∞ := finite_rect ..
  have ht : volume T < ∞ := finite_rect ..
  have iS : IntegrableOn (u n) (S n) volume := (integrableOn_const hs.ne).mono' (hu n).aestronglyMeasurable (ae_of_all _ (hM n))
  have iT : IntegrableOn (u n) T volume := (integrableOn_const ht.ne).mono' (hu n).aestronglyMeasurable (ae_of_all _ (hM n))
  have es := integral_inter_add_sdiff (s := S n) (t := T) (measurableSet_rect ..) iS
  have et := integral_inter_add_sdiff (s := T) (t := S n) (measurableSet_rect ..) iT
  rw [inter_comm T] at et
  have eq : (∫ q in S n, u n q) - ∫ q in T, u n q = (∫ q in S n \ T, u n q) - ∫ q in T \ S n, u n q := by linarith
  change ‖(∫ q in S n, u n q) - ∫ q in T, u n q‖ ≤ _
  rw [eq]; apply (norm_sub_le ..).trans
  have e₁ := measureReal_inter_add_sdiff (μ := volume) (s := S n) (t := T) (measurableSet_rect ..) hs.ne
  have e₂ := measureReal_inter_add_sdiff (μ := volume) (s := T) (t := S n) (measurableSet_rect ..) ht.ne
  rw [inter_comm T] at e₂
  have b₁ := norm_setIntegral_le_of_norm_le_const (f := u n) (s := S n \ T) ((measure_mono sdiff_subset).trans_lt hs) (fun q _ => hM n q)
  have b₂ := norm_setIntegral_le_of_norm_le_const (f := u n) (s := T \ S n) ((measure_mono sdiff_subset).trans_lt ht) (fun q _ => hM n q)
  rw [← eq_sub_of_add_eq' e₁, ← eq_sub_of_add_eq' e₂, mul_add]
  exact add_le_add b₁ b₂

end
end E101.Stationary.Scenery
