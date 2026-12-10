import Submission.Regular.ScoreBasic

/-! # Openness of the positive two-step score

Translate the five leaf indicators together in local `L¹` and take an a.e.-convergent
subsequence. Absolute continuity of the *two*-step displacement transfers the convergence
to typical pairs of turns. Thus for almost every first turn the five leaf averages converge
on this subsequence. At a successful parent, every test then remains positive eventually:
its open ban persists or its limiting leaf average is positive.
-/

namespace Erdos508.Regular
open MeasureTheory Set Filter Topology
open scoped ENNReal

private theorem shift_subseq {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : Integrable f) {u : ℕ → ℂ} {x : ℂ} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ z : ℂ,
      Tendsto (fun n => f (u (k n) + z)) atTop (𝓝 (f (x + z))) := by
  let τ (w : ℂ) : C(ℂ, ℂ) := ⟨fun z => w + z, continuous_const.add continuous_id⟩
  have hτ : Continuous τ := ContinuousMap.continuous_of_continuous_uncurry _ continuous_add
  have mp (w : ℂ) : MeasurePreserving (τ w) volume volume := measurePreserving_add_left volume w
  let g (w : ℂ) := Lp.compMeasurePreserving (τ w) (mp w) ((memLp_one_iff_integrable.2 hf).toLp f)
  have cg : Continuous g := continuous_const.compMeasurePreservingLp hτ mp (by simp)
  have hg (w : ℂ) : (g w : ℂ → E) =ᵐ[volume] fun z => f (w + z) :=
    ((memLp_one_iff_integrable.2 hf).comp_measurePreserving (mp w)).coeFn_toLp
  obtain ⟨k, hk, ha⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((cg.tendsto x).comp hu)).exists_seq_tendsto_ae
  refine ⟨k, hk, ?_⟩
  filter_upwards [ha, ae_all_iff.2 (fun n : ℕ => hg (u (k n))), hg x] with z hz hn hx
  simpa only [Function.comp_apply, hn, hx] using hz

private theorem bit_measurable {c : Coloring} (hc : Measurable c) (j : Name) :
    Measurable (bit c j) :=
  Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const measurable_const

private theorem bit_mem_unit (c : Coloring) (j : Name) (x : ℂ) : bit c j x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : c x = j <;> simp [bit, h]

private theorem norm_le_of_mem_unit {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : ‖v‖ ≤ 1 :=
  (Real.norm_of_nonneg hv.1).trans_le hv.2

/-- One subsequence works for almost every parent and all five neighbor tests. -/
private theorem avg_bit_subseq (R : Rim) {c : Coloring} (hc : Measurable c)
    {u : ℕ → ℂ} {x : ℂ} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ p ∂ R.law, ∀ j : Name,
      Tendsto (fun n => R.avg (bit c j) (u (k n) + p)) atTop (𝓝 (R.avg (bit c j) (x + p))) := by
  let B := Metric.ball x 3
  let f (y : ℂ) (j : Name) := bit c j y
  have mf : Measurable f := measurable_pi_lambda _ fun j => bit_measurable hc j
  have hf : Integrable (B.indicator f) := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 <|
    IntegrableOn.of_bound measure_ball_lt_top mf.aestronglyMeasurable 1 <|
      .of_forall fun y => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
        norm_le_of_mem_unit (bit_mem_unit c j y)
  obtain ⟨k, hk, ha⟩ := shift_subseq hf hu
  have hpairs := Measure.ae_ae_of_ae_prod <|
    ae_of_ae_map (measurable_fst.add measurable_snd).aemeasurable (R.two_ac.ae_le ha)
  refine ⟨k, hk, ?_⟩
  filter_upwards [hpairs, R.unit_ae] with p hp hp1
  intro j
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => ((bit_measurable hc j).comp (measurable_const_add (u (k n) + p))).aestronglyMeasurable)
    (integrable_const _) (fun _ => .of_forall fun _ => norm_le_of_mem_unit (bit_mem_unit ..))
  filter_upwards [hp, R.unit_ae] with d hd hd1
  have hin : x + (p + d) ∈ B := by
    change dist (x + (p + d)) x < 3
    rw [dist_eq_norm, add_sub_cancel_left]
    have := norm_add_le p d
    linarith
  have hev : ∀ᶠ n in atTop, u (k n) + (p + d) ∈ B :=
    ((hu.comp hk.tendsto_atTop).add_const (p + d)).eventually (Metric.isOpen_ball.mem_nhds hin)
  change Tendsto (fun n => B.indicator f (u (k n) + (p + d))) atTop
    (𝓝 (B.indicator f (x + (p + d)))) at hd
  rw [indicator_of_mem hin] at hd
  simpa only [Function.comp_apply, add_assoc, f] using (tendsto_pi_nhds.1 hd j).congr' <|
    hev.mono fun n hn => congrFun (indicator_of_mem hn f) j

private theorem avg_mem_unit (R : Rim) {f : ℂ → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : ℂ) :
    R.avg f x ∈ Icc (0 : ℝ) 1 := by
  have hn : ‖R.avg f x‖ ≤ 1 := by
    simpa only [Rim.avg, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := R.law) (.of_forall fun d => norm_le_of_mem_unit (hf (x + d)))
  exact ⟨integral_nonneg fun d => (hf (x + d)).1, (Real.le_norm_self _).trans hn⟩

private theorem ban_max_unit (s : Set ℂ) (x : ℂ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    max (s.indicator (fun _ => (1 : ℝ)) x) v ∈ Icc (0 : ℝ) 1 :=
  ⟨hv.1.trans (le_max_right ..), max_le (by by_cases h : x ∈ s <;> simp [h]) hv.2⟩

private theorem ban_max_pos (s : Set ℂ) (x : ℂ) (v : ℝ) :
    0 < max (s.indicator (fun _ => (1 : ℝ)) x) v ↔ x ∈ s ∨ 0 < v := by
  by_cases h : x ∈ s <;> simp [h]

private theorem deny_mem_unit (R : Rim) (V : Bans) (c : Coloring) (j : Name) (x : ℂ) :
    deny R V c j x ∈ Icc (0 : ℝ) 1 :=
  ban_max_unit _ _ (avg_mem_unit R (bit_mem_unit c j) x)

private theorem parent_mem_unit (R : Rim) (V : Bans) (c : Coloring) (b : Name) (x : ℂ) :
    parentScore R V c b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun j _ => (deny_mem_unit R V c j x).1,
    Finset.prod_le_one (fun j _ => (deny_mem_unit R V c j x).1) fun j _ => (deny_mem_unit R V c j x).2⟩

private theorem parent_measurable (R : Rim) {V : Bans} (hV : ∀ j, IsOpen (V j))
    {c : Coloring} (hc : Measurable c) (b : Name) : Measurable (parentScore R V c b) := by
  apply (Finset.univ.erase b).measurable_fun_prod
  intro j _
  have hm : Measurable (R.avg (bit c j)) := ((bit_measurable hc j).comp
    (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_const.indicator (hV j).measurableSet).max hm

private theorem not_avg_pos_iff (R : Rim) {f : ℂ → ℝ} (hm : Measurable f)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : ℂ) :
    ¬ 0 < R.avg f x ↔ ∀ᵐ p ∂ R.law, f (x + p) = 0 := by
  have hi : Integrable (fun p => f (x + p)) R.law := Integrable.of_bound
    (hm.comp (measurable_const_add x)).aestronglyMeasurable 1
    (.of_forall fun p => norm_le_of_mem_unit (hf (x + p)))
  have h0 : 0 ≤ fun p => f (x + p) := fun p => (hf (x + p)).1
  constructor
  · intro h
    exact (integral_eq_zero_iff_of_nonneg h0 hi).1 (le_antisymm (not_lt.mp h) (integral_nonneg h0))
  · intro h
    exact not_lt_of_ge (integral_eq_zero_of_ae h).le

/-- Off the positive branch locus, almost every parent fails. Passing to the
subsequence preserves this assertion at the limit, since each successful parent
would eventually pass all its finitely many tests. -/
private theorem isOpen_avg_parent (R : Rim) {V : Bans} (hV : ∀ j, IsOpen (V j))
    {c : Coloring} (hc : Measurable c) (b : Name) :
    IsOpen {x | 0 < R.avg (parentScore R V c b) x} := by
  apply isClosed_compl_iff.mp
  apply IsSeqClosed.isClosed
  intro u x hfail hu
  obtain ⟨k, hk, ha⟩ := avg_bit_subseq R hc hu
  have hz := not_avg_pos_iff R (parent_measurable R hV hc b) (parent_mem_unit R V c b)
  have hzseq (n : ℕ) := (hz (u (k n))).1 (hfail (k n))
  apply (hz x).2
  filter_upwards [ha, ae_all_iff.2 hzseq] with p hav hzero
  by_contra hne
  have htest (j : Name) (hj : j ∈ Finset.univ.erase b) :
      ∀ᶠ n in atTop, 0 < deny R V c j (u (k n) + p) := by
    have hden : deny R V c j (x + p) ≠ 0 := Finset.prod_ne_zero_iff.1 hne j hj
    have hpos := (deny_mem_unit R V c j (x + p)).1.lt_of_ne hden.symm
    rcases (ban_max_pos _ _ _).1 hpos with hban | hbit
    · filter_upwards [((hu.comp hk.tendsto_atTop).add_const p).eventually ((hV j).mem_nhds hban)]
        with n hn using (ban_max_pos _ _ _).2 (.inl hn)
    · filter_upwards [(hav j).eventually (lt_mem_nhds hbit)] with n hn using
        (ban_max_pos _ _ _).2 (.inr hn)
  obtain ⟨n, hn⟩ := ((eventually_all_finset _).2 htest).exists
  exact (Finset.prod_pos hn).ne' (hzero n)

/-- With open forbidden-name sets and Borel leaf labels, the strictly positive
locus of the two-step score is open. -/
theorem isOpen_score (R : Rim) (V : Bans) (hV : ∀ j, IsOpen (V j))
    (c : Coloring) (hc : Measurable c) (a : Name) : IsOpen {x | 0 < score R V c a x} := by
  have heq : {x | 0 < score R V c a x} =
      ⋂ b ∈ Finset.univ.erase a, (V b ∪ {x | 0 < R.avg (parentScore R V c b) x}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_union]
    constructor
    · intro h b hb
      apply (ban_max_pos _ _ _).1
      have hn := Finset.prod_ne_zero_iff.1 h.ne' b hb
      exact (ban_max_unit (V b) x (avg_mem_unit R (parent_mem_unit R V c b) x)).1.lt_of_ne hn.symm
    · intro h
      exact Finset.prod_pos fun b hb => (ban_max_pos _ _ _).2 (h b hb)
  rw [heq]
  exact isOpen_biInter_finset fun b _ => (hV b).union (isOpen_avg_parent R hV hc b)

end Erdos508.Regular
