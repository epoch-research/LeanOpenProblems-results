import Submission.Regular.Basic
import Submission.Regular.ScoreBasic

/-! # Saturation of a minimum-cost name

For each competitor `b`, first clear the `b`-sites that can take a missing third
name. Minimality then forces an allowed `b` at an `a`-site to have positive rim
mass of *retained* `b`-sites. Edge reversal supplies the `a`-test at those sites.
Only incidence measure and a.e. list constraints are used.
-/

namespace Erdos508.Regular
open MeasureTheory Set Filter

namespace Saturation

private theorem bit_meas {c : Coloring} (hc : Measurable c) (i : Name) : Measurable (bit c i) :=
  Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const measurable_const

private theorem bit_unit (c : Coloring) (i : Name) (x : ℂ) : bit c i x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : c x = i <;> simp [bit, h]

private theorem norm_of_unit {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : ‖v‖ ≤ 1 :=
  (Real.norm_of_nonneg hv.1).trans_le hv.2

private theorem avg_meas (R : Rim) {f : ℂ → ℝ} (hf : Measurable f) : Measurable (R.avg f) :=
  (hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

private theorem avg_unit (R : Rim) {f : ℂ → ℝ} (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1) (x : ℂ) :
    R.avg f x ∈ Icc (0 : ℝ) 1 := by
  have hn : ‖R.avg f x‖ ≤ 1 := by
    simpa only [Rim.avg, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := R.law) (.of_forall fun d => norm_of_unit (hf (x + d)))
  exact ⟨integral_nonneg fun d => (hf (x + d)).1, (Real.le_norm_self _).trans hn⟩

private theorem avg_zero_iff (R : Rim) {f : ℂ → ℝ} (hm : Measurable f)
    (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1) (x : ℂ) :
    R.avg f x = 0 ↔ ∀ᵐ d ∂ R.law, f (x + d) = 0 :=
  integral_eq_zero_iff_of_nonneg (fun d => (hf (x + d)).1)
    (Integrable.of_bound (hm.comp (measurable_const_add x)).aestronglyMeasurable 1
      (.of_forall fun d => norm_of_unit (hf (x + d))))

private theorem avg_bit_zero_iff (R : Rim) {c : Coloring} (hc : Measurable c) (i : Name) (x : ℂ) :
    R.avg (bit c i) x = 0 ↔ ∀ᵐ d ∂ R.law, c (x + d) ≠ i := by
  rw [avg_zero_iff R (bit_meas hc i) (bit_unit c i)]
  simp [bit]

private theorem deny_meas (R : Rim) {V : Bans} (hV : ∀ i, MeasurableSet (V i)) {c : Coloring}
    (hc : Measurable c) (i : Name) : Measurable (deny R V c i) :=
  (measurable_const.indicator (hV i)).max (avg_meas R (bit_meas hc i))

private theorem deny_unit (R : Rim) (V : Bans) (c : Coloring) (i : Name) (x : ℂ) :
    deny R V c i x ∈ Icc (0 : ℝ) 1 := by
  have h := avg_unit R (bit_unit c i) x
  refine ⟨h.1.trans (le_max_right ..), max_le ?_ h.2⟩
  by_cases hx : x ∈ V i <;> simp [hx]

private theorem parent_meas (R : Rim) {V : Bans} (hV : ∀ i, MeasurableSet (V i)) {c : Coloring}
    (hc : Measurable c) (b : Name) : Measurable (parentScore R V c b) :=
  (Finset.univ.erase b).measurable_fun_prod fun j _ => deny_meas R hV hc j

private theorem parent_unit (R : Rim) (V : Bans) (c : Coloring) (b : Name) (x : ℂ) :
    parentScore R V c b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun j _ => (deny_unit R V c j x).1,
    Finset.prod_le_one (fun j _ => (deny_unit R V c j x).1) fun j _ => (deny_unit R V c j x).2⟩

private noncomputable abbrev edges (R : Rim) := (volume : Measure ℂ).prod R.law

/-- Translate the root by the step, then negate the step. Neither operation
changes edge measure; in particular the one-step law need not have an area density. -/
private theorem reverse_preserving (R : Rim) :
    MeasurePreserving (fun p : ℂ × ℂ => (p.1 + p.2, -p.2)) (edges R) (edges R) := by
  have hn : MeasurePreserving (fun d : ℂ => -d) R.law R.law := ⟨measurable_neg, R.neg⟩
  exact ((MeasurePreserving.id volume).prod hn).comp (measurePreserving_add_prod volume R.law)

private theorem ae_at_neighbor (R : Rim) {P : ℂ → Prop} (h : ∀ᵐ x : ℂ, P x) :
    ∀ᵐ x : ℂ, ∀ᵐ d ∂ R.law, P (x + d) := by
  have hroot : ∀ᵐ p ∂ edges R, P p.1 := Measure.quasiMeasurePreserving_fst.ae h
  exact Measure.ae_ae_of_ae_prod ((reverse_preserving R).quasiMeasurePreserving.ae hroot)

/-- In either orientation of a typical edge the root sees the color of the other end. -/
private theorem sees_both (R : Rim) {c : Coloring} (hc : Measurable c) :
    ∀ᵐ x : ℂ, ∀ᵐ d ∂ R.law,
      0 < R.avg (bit c (c (x + d))) x ∧ 0 < R.avg (bit c (c x)) (x + d) := by
  have sees (j : Name) : ∀ᵐ p ∂ edges R, c (p.1 + p.2) = j → 0 < R.avg (bit c j) p.1 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · apply Eventually.of_forall
      intro x
      by_cases h : 0 < R.avg (bit c j) x
      · exact .of_forall fun _ _ => h
      · have hz := le_antisymm (le_of_not_gt h) (avg_unit R (bit_unit c j) x).1
        filter_upwards [(avg_bit_zero_iff R hc j x).1 hz] with d hd using fun he => (hd he).elim
    · exact (measurableSet_eq_fun (hc.comp (measurable_fst.add measurable_snd)) measurable_const).imp
        (measurableSet_lt measurable_const ((avg_meas R (bit_meas hc j)).comp measurable_fst))
  have hf : ∀ᵐ p ∂ edges R, 0 < R.avg (bit c (c (p.1 + p.2))) p.1 := by
    filter_upwards [ae_all_iff.2 sees] with p hp using hp _ rfl
  have hr := (reverse_preserving R).quasiMeasurePreserving.ae hf
  simpa only [add_neg_cancel_right] using Measure.ae_ae_of_ae_prod (hf.and hr)

/-- Change any number of sites of one old color simultaneously. Edges with two
changed ends had equal old colors; an edge with one changed end cannot hit the
receiving name, by the zero rim test in that orientation. -/
private theorem repaint (R : Rim) {V : Bans} {c k : Coloring} (hc : Spatial R V c)
    (mk : Measurable k) (t : Name)
    (hchange : ∀ x, k x ≠ c x → c x = t ∧ x ∉ V (k x) ∧ R.avg (bit c (k x)) x = 0) :
    Spatial R V k := by
  refine ⟨mk, ?_, ?_⟩
  · filter_upwards [hc.proper, sees_both R hc.meas] with x hproper hsees
    filter_upwards [hproper, hsees] with d hd hs
    intro he
    by_cases hx : k x = c x <;> by_cases hy : k (x + d) = c (x + d)
    · exact hd (hx.symm.trans (he.trans hy))
    · have hz := (hchange _ hy).2.2
      rw [← he, hx] at hz
      exact hs.2.ne' hz
    · have hz := (hchange _ hx).2.2
      rw [he, hy] at hz
      exact hs.1.ne' hz
    · exact hd ((hchange _ hx).1.trans (hchange _ hy).1.symm)
  · filter_upwards [hc.allowed] with x hx
    by_cases he : k x = c x
    · simpa only [he] using hx
    · exact (hchange x he).2.1

/-- A Borel choice from a finite family wherever at least one test succeeds. -/
private theorem select_name (M : Name → Set ℂ) (hM : ∀ j, MeasurableSet (M j)) (t : Finset Name) :
    ∃ g : Coloring, Measurable g ∧ ∀ x, (∃ j ∈ t, x ∈ M j) → x ∈ M (g x) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, measurable_const, by simp⟩
  | insert j t _ ih =>
    obtain ⟨g, mg, hg⟩ := ih
    refine ⟨fun x => if x ∈ M j then j else g x, Measurable.ite (hM j) measurable_const mg, ?_⟩
    intro x hx
    by_cases hj : x ∈ M j
    · simpa only [if_pos hj] using hj
    · simp only [if_neg hj]
      exact hg x (by simpa only [Finset.exists_mem_insert, hj, false_or] using hx)

private theorem missing_of_deny_zero (R : Rim) {V : Bans} {c : Coloring} {j : Name} {x : ℂ}
    (hz : deny R V c j x = 0) : x ∉ V j ∧ R.avg (bit c j) x = 0 := by
  have hl : (V j).indicator (fun _ => (1 : ℝ)) x ≤ 0 := (le_max_left ..).trans hz.le
  refine ⟨fun hx => ?_, le_antisymm ((le_max_right ..).trans hz.le) (avg_unit R (bit_unit c j) x).1⟩
  simp only [indicator_of_mem hx, not_le_of_gt zero_lt_one] at hl

/-- The first repaint preserves `a` exactly. Its `b`-fiber consists precisely of
the old `b`-sites where every third name has a positive denial. -/
private theorem clear_soft (R : Rim) {V : Bans} (hV : ∀ i, MeasurableSet (V i))
    {w : ℂ → ℝ} {a b : Name} {c : Coloring} (hm : Minimizes R V w a c) (hba : b ≠ a) :
    ∃ k : Coloring, Minimizes R V w a k ∧ (∀ x, k x = a ↔ c x = a) ∧
      ∀ x, k x = b ↔ c x = b ∧ ∀ j, j ≠ a → j ≠ b → 0 < deny R V c j x := by
  classical
  let M (j : Name) : Set ℂ := {x | j ≠ a ∧ j ≠ b ∧ deny R V c j x = 0}
  have hM (j : Name) : MeasurableSet (M j) := (MeasurableSet.const _).inter <|
    (MeasurableSet.const _).inter (measurableSet_eq_fun (deny_meas R hV hm.meas j) measurable_const)
  obtain ⟨g, mg, hg⟩ := select_name M hM Finset.univ
  let S := {x | c x = b} ∩ ⋃ j, M j
  have hS : MeasurableSet S := (measurableSet_eq_fun hm.meas measurable_const).inter (.iUnion hM)
  have chosen (x : ℂ) (hx : x ∈ S) : g x ≠ a ∧ g x ≠ b ∧ deny R V c (g x) x = 0 := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx.2
    exact hg x ⟨j, Finset.mem_univ _, hj⟩
  let k : Coloring := fun x => if x ∈ S then g x else c x
  have hsp : Spatial R V k := by
    apply repaint R (k := k) hm.toSpatial (Measurable.ite hS mg hm.meas) b
    intro x hd
    by_cases hx : x ∈ S
    · exact ⟨hx.1, by simpa only [k, if_pos hx] using missing_of_deny_zero R (chosen x hx).2.2⟩
    · exact (hd (if_neg hx)).elim
  have ha (x : ℂ) : k x = a ↔ c x = a := by
    by_cases hx : x ∈ S
    · have hxb : c x = b := hx.1
      simp only [k, if_pos hx, (chosen x hx).1, hxb, hba]
    · simp only [k, if_neg hx]
  have heq : cost w k a = cost w c a := by
    apply integral_congr_ae (.of_forall fun x => ?_)
    simp only [bit, ha x]
  refine ⟨k, ⟨hsp, fun l hl => heq.le.trans (hm.least l hl)⟩, ha, ?_⟩
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨hga, hgb, hz⟩ := chosen x hx
    constructor
    · exact fun h => (hgb (by simpa only [k, if_pos hx] using h)).elim
    · exact fun h => ((h.2 (g x) hga hgb).ne' hz).elim
  · rw [show k x = c x from if_neg hx]
    refine ⟨fun hxb => ⟨hxb, fun j hja hjb => ?_⟩, And.left⟩
    apply lt_of_le_of_ne (deny_unit R V c j x).1
    exact fun h => hx ⟨hxb, mem_iUnion.2 ⟨j, hja, hjb, h.symm⟩⟩

/-- A competitor with a smaller `a`-fiber must keep almost all of the old fiber:
minimality forces equality in the integral inequality, and the weight is a.e. positive. -/
private theorem keeps_minimal (R : Rim) {V : Bans} {w : ℂ → ℝ} (hw : Integrable w)
    (hp : ∀ᵐ x : ℂ, 0 < w x) {a : Name} {c k : Coloring} (hm : Minimizes R V w a c)
    (hk : Spatial R V k) (hsub : ∀ x, k x = a → c x = a) : ∀ᵐ x : ℂ, c x = a → k x = a := by
  have hi {l : Coloring} (ml : Measurable l) : Integrable (fun x => w x * bit l a x) :=
    hw.mul_bdd (bit_meas ml a).aestronglyMeasurable (.of_forall fun x => norm_of_unit (bit_unit l a x))
  have hle : (fun x => w x * bit k a x) ≤ᵐ[volume] fun x => w x * bit c a x := by
    filter_upwards [hp] with x hpos
    apply mul_le_mul_of_nonneg_left _ hpos.le
    by_cases h : k x = a
    · simp [bit, h, hsub x h]
    · rw [show bit k a x = 0 from if_neg h]
      exact (bit_unit c a x).1
  have he := (integral_eq_iff_of_ae_le (hi hk.meas) (hi hm.meas) hle).1
    (le_antisymm (integral_mono_ae (hi hk.meas) (hi hm.meas) hle) (hm.least k hk))
  filter_upwards [hp, he] with x hpos hx
  intro hca
  by_contra hka
  exact hpos.ne (by simpa only [bit, hca, hka, if_true, if_false, mul_zero, mul_one] using hx)

/-- The second repaint: wherever `a` could take `b`, do so simultaneously.
The preceding cost test shows this set is null. -/
private theorem sees_allowed (R : Rim) {V : Bans} (hV : ∀ i, MeasurableSet (V i))
    {w : ℂ → ℝ} (hw : Integrable w) (hp : ∀ᵐ x : ℂ, 0 < w x) {a b : Name} {c : Coloring}
    (hm : Minimizes R V w a c) (hba : b ≠ a) :
    ∀ᵐ x : ℂ, c x = a → x ∉ V b → 0 < R.avg (bit c b) x := by
  classical
  let S : Set ℂ := {x | c x = a ∧ x ∉ V b ∧ R.avg (bit c b) x = 0}
  have hS : MeasurableSet S := (measurableSet_eq_fun hm.meas measurable_const).inter <|
    (hV b).compl.inter (measurableSet_eq_fun (avg_meas R (bit_meas hm.meas b)) measurable_const)
  let k : Coloring := fun x => if x ∈ S then b else c x
  have hsp : Spatial R V k := by
    apply repaint R (k := k) hm.toSpatial (Measurable.ite hS measurable_const hm.meas) a
    intro x hd
    by_cases hx : x ∈ S
    · rw [show k x = b from if_pos hx]
      exact ⟨hx.1, hx.2.1, hx.2.2⟩
    · exact (hd (if_neg hx)).elim
  have hsub (x : ℂ) (h : k x = a) : c x = a := by
    by_cases hx : x ∈ S
    · exact hx.1
    · simpa only [k, if_neg hx] using h
  filter_upwards [keeps_minimal R hw hp hm hsp hsub] with x hkeep
  intro ha hv
  by_contra! hle
  have hx : x ∈ S := ⟨ha, hv, le_antisymm hle (avg_unit R (bit_unit c b) x).1⟩
  exact hba (by simpa only [k, if_pos hx] using hkeep ha)

/-- A retained neighbor certifies every third name by definition and, for
a.e. edge from `a`, certifies `a` itself by reversal. -/
private theorem branch_pos (R : Rim) {V : Bans} (hV : ∀ i, MeasurableSet (V i))
    {w : ℂ → ℝ} (hw : Integrable w) (hp : ∀ᵐ x : ℂ, 0 < w x) {a b : Name} {c : Coloring}
    (hm : Minimizes R V w a c) (hba : b ≠ a) :
    ∀ᵐ x : ℂ, c x = a →
      0 < max ((V b).indicator (fun _ => (1 : ℝ)) x) (R.avg (parentScore R V c b) x) := by
  obtain ⟨k, hk, hka, hkb⟩ := clear_soft R hV hm hba
  filter_upwards [sees_allowed R hV hw hp hk hba, sees_both R hm.meas] with x hmass hedge
  intro hxa
  by_cases hv : x ∈ V b
  · exact lt_of_lt_of_le (by simp [hv]) (le_max_left _ _)
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  have hpos := hmass ((hka x).2 hxa) hv
  by_contra! hle
  have hz := le_antisymm hle (avg_unit R (parent_unit R V c b) x).1
  have hrim := (avg_zero_iff R (parent_meas R hV hm.meas b) (parent_unit R V c b) x).1 hz
  refine hpos.ne' ((avg_bit_zero_iff R hk.meas b x).2 ?_)
  filter_upwards [hrim, hedge] with d hd hsee
  intro hb
  have hparent : 0 < parentScore R V c b (x + d) := by
    apply Finset.prod_pos
    intro j hj
    by_cases hja : j = a
    · subst j
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      simpa only [hxa] using hsee.2
    · exact ((hkb _).1 hb).2 j hja (Finset.ne_of_mem_erase hj)
  exact hparent.ne' hd

/-- Soundness needs no minimality. A typical parent cannot deny its own name;
if the root is `b`, almost every neighbor differs from `b` and hence has zero
`b`-parent score. -/
private theorem score_sound (R : Rim) {V : Bans} {c : Coloring} (hc : Spatial R V c) (a : Name) :
    ∀ᵐ x : ℂ, 0 < score R V c a x → c x = a := by
  have own : ∀ᵐ y : ℂ, deny R V c (c y) y = 0 := by
    filter_upwards [hc.allowed, hc.proper] with y hv hy
    have hz := (avg_bit_zero_iff R hc.meas (c y) y).2 (hy.mono fun d hd => hd.symm)
    simp only [deny, indicator_of_notMem hv, hz, max_self]
  filter_upwards [hc.allowed, hc.proper, ae_at_neighbor R own] with x hv hdiff hown
  intro hpos
  by_contra hne
  have hz : R.avg (parentScore R V c (c x)) x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hdiff, hown] with d hd ho
    exact Finset.prod_eq_zero (Finset.mem_erase_of_ne_of_mem hd.symm (Finset.mem_univ _)) ho
  apply hpos.ne'
  apply Finset.prod_eq_zero (Finset.mem_erase_of_ne_of_mem hne (Finset.mem_univ _))
  simp only [indicator_of_notMem hv, hz, max_self]

end Saturation

/-- For open bans and an a.e. strictly positive integrable weight, the positive
two-step score of a minimizing name is its color class modulo area zero. -/
theorem saturate (R : Rim) (V : Bans) (hV : ∀ i, IsOpen (V i)) (w : ℂ → ℝ) (hw : Integrable w)
    (hp : ∀ᵐ x : ℂ, 0 < w x) (a : Name) (c : Coloring) (hm : Minimizes R V w a c) :
    ∀ᵐ x : ℂ, 0 < score R V c a x ↔ c x = a := by
  have hb (b : {i : Name // i ≠ a}) := Saturation.branch_pos R (fun i => (hV i).measurableSet) hw hp hm b.2
  filter_upwards [Saturation.score_sound R hm.toSpatial a, ae_all_iff.2 hb] with x hs hx
  exact ⟨hs, fun ha => Finset.prod_pos fun b hmem => hx ⟨b, Finset.ne_of_mem_erase hmem⟩ ha⟩

end Erdos508.Regular
