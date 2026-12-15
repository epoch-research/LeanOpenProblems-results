import Submission.U.Base

noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

private def cropX (z : Lens Y C F) : Pay := fun i p => clip (-1) 1 ((z.atI i).X p)

-- The crop keeps the order of each original row. Its clipped abscissa has
-- total variation at most four per row, against a quadratic normalization.
private lemma slowX (w : Crop z) : Slow w.B.s (cropX z) := by
  obtain ⟨A,_,ha⟩ := w.B.count
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := A * 4)).div_atTop w.B.big)
    (Eventually.of_forall fun i => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (w.B.s i).pos.le) ?_
  filter_upwards [ha] with i hi
  let b : Rows (w.B.s i).P (z.atI i).X :=
    { (w.B.p i).rows with
      inc := by
        intro p hp q hq h hr
        have hc := (w.B.p i).rows.inc p hp q hq h hr
        rw [w.chart] at hc
        exact mul_le_mul_of_nonneg_left (sub_le_sub hc le_rfl) (inv_nonneg.mpr (z.pos i).le) }
  have hm : ∀ p ∈ (w.B.s i).P, Prod.fst p ∈ (w.B.p i).n.L := fun _ hp => (mem_pairs.mp hp).1
  have hs : 0 < w.B.size i := w.B.pos i
  rw [show A * 4 / w.B.size i = A * w.B.size i * 4 / w.B.size i ^ 2 by field_simp]
  refine div_le_div_of_nonneg_right ?_ (w.B.s i).pos.le
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ _l ∈ (w.B.p i).n.L, (4:ℝ)) (Finset.sum_le_sum fun l _ => ?_) ?_
  · refine (Finset.sum_congr rfl (fun p _ => abs_sub_comm _ _)).le.trans ?_
    exact (b.clip_var l (show (-1:ℝ) ≤ 1 by norm_num)).trans_eq (by norm_num)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hi (by norm_num)

-- On a compact ball uniform continuity controls small steps, and boundedness
-- charges the other steps to the variation of the abscissa.
private lemma watch_comp {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {s : Stream} (hl : Limited s) {x : Pay} (hx : Slow s x)
    {y : ℕ → Pair → E} {R : ℝ} (hy : ∀ i p, ‖y i p‖ ≤ R)
    (hd : ∀ i, ∀ p ∈ (s i).P, dist (y i ((s i).step p)) (y i p) = |x i ((s i).step p) - x i p|)
    {φ : E → ℝ} (hc : Continuous φ) : Watch s (fun i p => φ (y i p)) := by
  have hK := isCompact_closedBall (0:E) R
  have hmem (i p) : y i p ∈ Metric.closedBall (0:E) R := by simpa using hy i p
  obtain ⟨M,hm⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let L := |M| + 1
  have hL : 0 < L := by unfold L; positivity
  have hb (i p) : |φ (y i p)| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact (hm _ (hmem i p)).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨⟨L,hL,Eventually.of_forall fun i p _ => hb i p⟩,?_⟩
  obtain ⟨A,hA,ha⟩ := hl
  refine tendsto_order.mpr ⟨fun _ hr => Eventually.of_forall fun i => hr.trans_le
    (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (s i).pos.le),?_⟩
  intro ε he
  let t := ε / 2 / A
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨δ,hδ,hsmall⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc.continuousOn) t ht
  let D := 2 * L / δ
  have hD : 0 < D := by unfold D; positivity
  have hlim := hx.const_mul D
  rw [mul_zero] at hlim
  filter_upwards [ha,hlim.eventually_lt_const (half_pos he)] with i hi hvar
  have hconst : (s i).avg (fun _ => t) ≤ ε / 2 :=
    (ForecastAux.avg_bound hi ht.le _ (fun _ _ => le_rfl)).trans_eq (mul_div_cancel₀ _ hA.ne')
  refine lt_of_le_of_lt ?_ ((add_lt_add_of_le_of_lt hconst hvar).trans_eq (add_halves ε))
  rw [Clock.avg, Clock.avg, Clock.avg, ← mul_div_assoc, ← add_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp => ?_) (s i).pos.le
  rw [← hd i p hp]
  by_cases h : dist (y i ((s i).step p)) (y i p) < δ
  · rw [← Real.dist_eq]
    exact (hsmall _ (hmem i _) _ (hmem i _) h).le.trans
      (le_add_of_nonneg_right (mul_nonneg hD.le dist_nonneg))
  · refine (abs_sub _ _).trans ((add_le_add (hb i _) (hb i _)).trans ?_)
    rw [← two_mul, ← div_mul_cancel₀ (2 * L) hδ.ne']
    exact (mul_le_mul_of_nonneg_left (le_of_not_gt h) hD.le).trans (le_add_of_nonneg_left ht.le)

-- Assign bounded slow marking approximating given continuous film values on active probes of a crop.
theorem display {κ : Type} [Fintype κ] (Q : N.Film z κ) (w : Crop z) :
    ∃ f : Pay, Watch w.pulse.s f ∧ ∀ {l : Line z} {p : ℕ → Pair}, Probe l p →
      (∀ᶠ i in z.U, p i ∈ w.pulse.A i) → ∀ {q : Pt}, Tendsto (fun i => (z.atI i).x (p i)) z.U (𝓝 q) →
      Tendsto (fun i => f i (p i)) z.U (𝓝 (Q.ev (Q.val l) q)) := by
  obtain ⟨g,hg⟩ := Q.seen
  obtain ⟨A,hA,ha⟩ := Q.bd
  let R := A + 2 * a.K + 4
  have hR : 1 ≤ R := by unfold R; linarith [a.hk]
  -- Cut off the coefficient, slope and intercept together, once per row.
  let d (i : ℕ) (v : V) : Vec κ × Pt := (g i v,(z.atI i).m v,(z.atI i).b v)
  let u (i : ℕ) (v : V) := if ‖d i v‖ < R then d i v else 0
  let y (i : ℕ) (p : Pair) := (u i p.1, cropX z i p)
  let predict : (Vec κ × Pt) × ℝ → Vec κ × Pt := fun t =>
    (t.1.1,t.2,t.1.2.1 * t.2 + t.1.2.2)
  let φ := Function.uncurry Q.ev ∘ predict
  have hc : Continuous φ := Q.ct.comp (by unfold predict; fun_prop)
  refine ⟨fun i p => φ (y i p),watch_comp w.B.lim (slowX w) (R := R) (y := y) ?_ ?_ hc,?_⟩
  · intro i p
    refine max_le ?_ ?_
    · change ‖u i p.1‖ ≤ R
      unfold u; split
      · exact le_of_lt ‹_›
      · rw [norm_zero]; exact zero_le_one.trans hR
    · change ‖cropX z i p‖ ≤ R
      rw [Real.norm_eq_abs]
      exact (abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩).trans hR
  · intro i p hp
    change dist (y i ((w.B.p i).rows.step p)) (y i p) = _
    simp only [y,Prod.dist_eq,(w.B.p i).rows.line p hp,dist_self,Real.dist_eq]
    exact max_eq_right (abs_nonneg _)
  · intro l p hp hactive q hq
    have hbox : ∀ᶠ i in z.U, (z.atI i).x (p i) ∈ box a :=
      hactive.mono fun _ hi => (mem_core.mp (Finset.mem_inter.mp hi).2).2
    have hx : Tendsto (fun i => cropX z i (p i)) z.U (𝓝 q.1) := by
      apply hq.fst_nhds.congr'
      filter_upwards [hbox] with i hi
      exact (show clip (-1) 1 ((z.atI i).X (p i)) = (z.atI i).X (p i) by
        rw [clip,min_eq_right hi.1.2,max_eq_right hi.1.1.le]).symm
    have h1 : |q.1| ≤ 1 := le_of_tendsto hq.fst_nhds.abs
      (hbox.mono fun _ hi => abs_le.mpr ⟨hi.1.1.le,hi.1.2⟩)
    have h2 : |q.2| ≤ a.K + 3 := by
      rw [← Real.norm_eq_abs]
      exact (norm_snd_le q).trans (le_of_tendsto hq.norm (hbox.mono fun _ hi => box_out hi))
    have hb : |l.b| ≤ a.K + 3 + a.K := by
      rw [show l.b = q.2 - l.m * q.1 by rw [hp.inc hq]; ring]
      refine (abs_sub _ _).trans (add_le_add h2 ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans l.mag
    have hr : ‖(Q.val l,l.m,l.b)‖ < R := by
      simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff,R]
      exact ⟨by linarith [ha l,a.hk],by linarith [l.mag,a.hk],by linarith⟩
    have hd : Tendsto (fun i => d i (l.seq i)) z.U (𝓝 (Q.val l,l.m,l.b)) :=
      (hg l).prodMk_nhds (l.slope.prodMk_nhds l.intercept)
    have hu : Tendsto (fun i => u i (p i).1) z.U (𝓝 (Q.val l,l.m,l.b)) := by
      apply hd.congr'
      filter_upwards [hp.mem,hd.norm.eventually_lt_const hr] with i hi hdi
      unfold u
      rw [(mem_row.mp hi).2,if_pos hdi]
    have ht := (hc.tendsto _).comp (hu.prodMk_nhds hx)
    have he : φ ((Q.val l,l.m,l.b),q.1) = Q.ev (Q.val l) q := by
      change Q.ev (Q.val l) (q.1,l.m * q.1 + l.b) = _
      rw [← hp.inc hq]
    rw [he] at ht
    exact ht

end Erdos104.U
