import Submission.G.Base

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

private lemma sum_on {S P : Finset Pair} (h : S ⊆ P) (b : ℝ) :
    (∑ p ∈ P, if p ∈ S then b else 0) = (S.card : ℝ) * b := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h, Finset.sum_const, nsmul_eq_mul]

theorem rare {f : Pay} (hb : Bounded Y.s f)
    (h : ∀ ε : ℝ, 0 < ε → ¬ Heavy Y (fun i => (Y.A i).filter fun p => ε ≤ |f i p|)) :
    Null Y.s (fun i p => Y.z i p * f i p) := by
  obtain ⟨D,hD,hP⟩ := Y.lim
  obtain ⟨B,hB,hf⟩ := hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let u := ε / 3 / D
  let δ := ε / 3 / B
  have hu : 0 < u := by unfold u; positivity
  let S (i : ℕ) := (Y.A i).filter fun p => u ≤ |f i p|
  have hn : ¬ ∀ᶠ i in Y.U, δ * (Y.s i).m ≤ (S i).card := fun hc =>
    h u hu ⟨δ, by unfold δ; positivity, hc.mono fun _ hi => ⟨Finset.filter_subset _ _,hi⟩⟩
  filter_upwards [Ultrafilter.eventually_not.mpr hn, hf, hP, Y.live.sub] with i hi hfi hp ha
  have h0 := (Y.s i).pos
  rw [Real.dist_eq, sub_zero, Clock.avg, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) h0.le), div_lt_iff₀ h0]
  calc
    _ ≤ ∑ p ∈ (Y.s i).P, (u + if p ∈ S i then B else 0) := by
      refine Finset.sum_le_sum fun p hpi => ?_
      by_cases hpa : p ∈ Y.A i
      · rw [Pulse.z, flag, if_pos hpa, one_mul]
        split_ifs with hps
        · exact (hfi p hpi).trans (le_add_of_nonneg_left hu.le)
        · rw [add_zero]
          exact le_of_not_ge fun hl => hps (Finset.mem_filter.mpr ⟨hpa,hl⟩)
      · rw [Pulse.z, flag, if_neg hpa, zero_mul, abs_zero]; split <;> positivity
    _ = ((Y.s i).P.card : ℝ) * u + (S i).card * B := by
      rw [Finset.sum_add_distrib, sum_on ((Finset.filter_subset _ _).trans ha.2),
        Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * (Y.s i).m * u + δ * (Y.s i).m * B := add_le_add
      (mul_le_mul_of_nonneg_right hp hu.le) (mul_le_mul_of_nonneg_right (lt_of_not_ge hi).le hB.le)
    _ < _ := by
      rw [mul_right_comm D, show D * u = ε / 3 from mul_div_cancel₀ _ hD.ne',
        mul_right_comm δ, show δ * B = ε / 3 from div_mul_cancel₀ _ hB.ne', ← add_mul]
      exact mul_lt_mul_of_pos_right (by linarith) h0

/-- A slow cutoff transfers positive density from the active level set to the marked dots. -/
private lemma marked_level (ht : 0 < τ) (hb : Bank Y C) {f : Pay} (hf : Bounded Y.s f)
    (hs : Slow Y.s f) {ε : ℝ} (he : 0 < ε)
    (hm : Heavy Y (fun i => (Y.A i).filter fun p => ε ≤ |min 0 (f i p)|)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in Y.U, δ * Y.size i ^ 2 ≤
      ((marked (Y.E i)).filter fun p => f i p ≤ -(ε / 2)).card := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨d,hd,hm⟩ := hm
  let φ : Pay := fun i p => max (-(ε / 2) - f i p) 0
  have hφ : ∀ᶠ i in Y.U, ∀ p ∈ (Y.s i).P, |φ i p| ≤ B := by
    filter_upwards [hf] with i hi p hp
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(abs_le.mp (hi p hp)).1]) hB.le
  have slow : Slow Y.s φ := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun i => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Y.s i).pos.le) ?_
    intro i
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (Y.s i).pos.le
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
  let J := τ * (ε / 2)
  have hJ : 0 < J := mul_pos ht (half_pos he)
  have hc := hb.freq.test hb.pos (f := φ) (Eventually.of_forall fun _ _ _ => le_max_right _ _)
    ⟨B,hB,hφ⟩ slow (J * d / 2) (by positivity)
  refine ⟨J * d / 2 / B, by positivity, ?_⟩
  filter_upwards [hc,hφ,hm,Y.live.sub] with i hi hiφ him ha
  let S := (Y.A i).filter fun p => ε ≤ |min 0 (f i p)|
  let T := (marked (Y.E i)).filter fun p => f i p ≤ -(ε / 2)
  have hS : S ⊆ (Y.s i).P := him.1.trans ha.2
  have hT : T ⊆ (Y.s i).P := (Finset.filter_subset _ _).trans (ha.1.trans ha.2)
  have hsum : (S.card : ℝ) * J - T.card * B ≤ J * d / 2 * Y.size i ^ 2 := by
    refine le_trans ?_ ((div_le_iff₀ (Y.s i).pos).mp hi)
    rw [← sum_on hS, ← sum_on hT, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [mul_sub]
    apply sub_le_sub
    · by_cases h : p ∈ S
      · obtain ⟨hpa,hl⟩ := Finset.mem_filter.mp h
        rw [if_pos h, Pulse.z, flag, if_pos hpa, mul_one, mul_comm _ τ]
        refine mul_le_mul_of_nonneg_left (le_max_of_le_left ?_) ht.le
        rw [abs_of_nonpos (min_le_left _ _)] at hl
        rcases min_choice 0 (f i p) with hu | hu <;> linarith
      · rw [if_neg h]
        exact mul_nonneg (le_max_right _ _) (mul_nonneg ht.le (by unfold Pulse.z flag; split <;> simp))
    · by_cases hw : p ∈ marked (Y.E i)
      · rw [Pulse.w, flag, if_pos hw, mul_one]
        by_cases hl : f i p ≤ -(ε / 2)
        · rw [if_pos (show p ∈ T from Finset.mem_filter.mpr ⟨hw,hl⟩)]
          exact (le_abs_self _).trans (hiφ p hp)
        · rw [if_neg (show p ∉ T from fun h => hl (Finset.mem_filter.mp h).2)]
          exact max_le (by linarith) le_rfl
      · rw [Pulse.w, flag, if_neg hw, mul_zero,
          if_neg (show p ∉ T from fun h => hw (Finset.mem_filter.mp h).1)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hB]
  have hsize : d * Y.size i ^ 2 ≤ (S.card : ℝ) := him.2
  linarith only [hsum, mul_le_mul_of_nonneg_right hsize hJ.le]

/-- Fix the ordered pair of roles before zooming in. -/
private lemma fixed_target {f : Pay} {ε δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ᶠ i in Y.U, δ * Y.size i ^ 2 ≤
      ((marked (Y.E i)).filter fun p => f i p ≤ -ε).card) :
    ∃ (r s : R) (F : ℕ → System), Target Y F ∧
      ∀ i e, e ∈ F i → r ≠ s ∧ f i (v e r,v e s) ≤ -ε := by
  let F (d : R × R) (i : ℕ) := (Y.E i).filter fun e =>
    d.1 ≠ d.2 ∧ f i (v e d.1,v e d.2) ≤ -ε
  have high : ∀ᶠ i in Y.U, ∃ d, δ / 9 * Y.size i ^ 2 ≤ (F d i).card := by
    filter_upwards [hm] with i hi
    let S := (marked (Y.E i)).filter fun p => f i p ≤ -ε
    let role (p : Pair) := (p.1.1,p.2.1)
    have hn : (Finset.univ : Finset (R × R)).card • (δ / 9 * Y.size i ^ 2) ≤ (S.card : ℝ) := by
      refine le_trans ?_ hi
      norm_num [R,nsmul_eq_mul]
      exact le_of_eq (by ring)
    obtain ⟨d,_,hd⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := S) (f := role) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hn
    have hsub : S.filter (fun p => role p = d) ⊆ (F d i).image (fun e => (v e d.1,v e d.2)) := by
      intro p hp
      obtain ⟨hps,rfl⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpm,hf⟩ := Finset.mem_filter.mp hps
      obtain ⟨e,he,hpd⟩ := Finset.mem_biUnion.mp hpm
      obtain ⟨r,s,hrs,rfl⟩ := dots_iff.mp hpd
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hrs,hf⟩,rfl⟩
    exact ⟨d,hd.trans (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le))⟩
  obtain ⟨d,hd⟩ := Time.choose (t := Y.t) high
  obtain ⟨⟨r,s⟩,hx⟩ := Y.t.fixed d
  refine ⟨r,s,F (r,s),⟨δ / 9, by positivity, ?_⟩,fun _ _ h => (Finset.mem_filter.mp h).2⟩
  filter_upwards [hd,hx] with i hi hxi
  rw [hxi] at hi
  exact ⟨Finset.filter_subset _ _,hi⟩

/-- The first unit cluster gives many rows, each with a bounded probe at a bad dot. -/
private lemma thick_level (z : Lens Y C F) {f : Pay} (hw : See Y.s C f) {r s : R} {ε : ℝ}
    (hF : ∀ i e, e ∈ F i → r ≠ s ∧ f i (v e r,v e s) ≤ -ε) :
    Thick (fun l : Line z => l.Active ∧ mean l f ≤ -ε) := by
  let S (i : ℕ) := cut (F (parent i)) (z.atI i).page.n.p
    (Metric.closedBall ((z.atI i).page.n.p (z.e i)) (z.r i / (↑(1 : ℕ) : ℝ)))
  have hm : ∀ᶠ i in z.U, (k i : ℝ)^2 ≤ z.bound 1 * (S i).card :=
    z.check.mono fun _ hi => (hi.2.2.2.2.1 1 le_rfl).1
  have hS : ∀ᶠ i in z.U, ∀ e ∈ S i, e ∈ (z.atI i).E ∧ ‖(z.atI i).pt e‖ ≤ 2 := by
    filter_upwards [z.check] with i hi e he
    obtain ⟨hf,hd⟩ := mem_cut.mp he
    have h0 : (z.atI i).pt (z.e i) = 0 := by
      change (z.r i)⁻¹ • ((z.atI i).page.n.p (z.e i) - (z.atI i).page.n.p (z.e i)) = 0
      rw [sub_self,smul_zero]
    refine ⟨hi.1 hf,le_trans ?_ (by norm_num : (1 : ℝ) ≤ 2)⟩
    rw [← dist_zero_right, ← h0, View.pt_dist, div_le_iff₀ (z.pos i), one_mul]
    simpa only [Nat.cast_one,div_one] using Metric.mem_closedBall.mp hd
  refine ⟨_, TwoAux.population (zero_lt_one.trans_le (z.factor 1)) hS hm r, ?_⟩
  intro l hl
  obtain ⟨e,he⟩ := Time.choose (t := z.time) (hl.mono fun _ h => Finset.mem_image.mp h)
  let p : ℕ → Pair := fun i => (v (e i) r,v (e i) s)
  have hbad : ∀ᶠ i in z.U, r ≠ s ∧ f (parent i) (p i) ≤ -ε :=
    he.mono fun i hi => hF _ _ (mem_cut.mp hi.1).1
  have hp : Probe l p := by
    constructor
    · filter_upwards [he,hS,hbad] with i hi hs hb
      exact mem_row.mpr ⟨(z.atI i).page.marks.pair (hs _ hi.1).1 hb.1,hi.2⟩
    · refine ⟨2,?_⟩
      filter_upwards [he,hS,hbad] with i hi hs hb
      obtain ⟨hm,hx⟩ := hs _ hi.1
      change ‖(z.atI i).x (v (e i) r,v (e i) s)‖ ≤ 2
      rwa [TwoAux.vertex_pt hm hb.1]
  refine ⟨hp.active.mp ?_, le_of_tendsto (hp.near hw.bound hw.calm) (hbad.mono fun _ h => h.2)⟩
  filter_upwards [he,hS,hbad,Y.t.inherit.eventually Y.live.sub] with i hi hs hb ha
  exact ha.1 (Finset.mem_biUnion.mpr ⟨e i,(hs _ hi.1).1,dots_iff.mpr ⟨r,s,hb.1,rfl⟩⟩)

theorem negative (ht : 0 < τ) (hb : Bank Y C) {f : Pay} (hw : See Y.s C f) (hs : Slow Y.s f)
    (h : ∀ {F : ℕ → System} (z : Lens Y C F) (ε : ℝ), 0 < ε →
      ¬ Thick (fun l : Line z => l.Active ∧ mean l f ≤ -ε)) : Null Y.s (minus Y f) := by
  have heq : minus Y f = fun i p => Y.z i p * min 0 (f i p) := by
    funext i p
    have hn : 0 ≤ Y.z i p := by unfold Pulse.z flag; split <;> simp
    rw [mul_min_of_nonneg _ _ hn, mul_zero]
  rw [heq]
  apply rare
  · obtain ⟨B,hB,hf⟩ := hw.bound
    exact ⟨B,hB,hf.mono fun i hi p hp => abs_min_le_max_abs_abs.trans
      (max_le (by simpa using hB.le) (hi p hp))⟩
  intro ε he hm
  obtain ⟨δ,hδ,hd⟩ := marked_level ht hb hw.bound hs he hm
  obtain ⟨r,s,F,hT,hF⟩ := fixed_target hδ hd
  obtain ⟨z⟩ := focus hb hT
  exact h z _ (half_pos he) (thick_level z hw hF)

end Erdos104.G
