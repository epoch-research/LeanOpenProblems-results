import Submission.NonFano.ReadyRates

/-! # Vanishing readiness at the sharp second moment

The estimates have different diagonal errors: order `1/n` for independent
groups, order `1/√n` for distinct slots in the same star. Only after taking
the product probability for the 23 independent readiness tests do we use
the forbidden-sample hypothesis.
-/

namespace NonFano.StarTest
open Filter Finset ThickUI
universe u
section Host
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The shared-leaf list comparison tested by the first two blue slots. -/
def ListFailure (x y z : V) : Prop := joint G x y ≠ joint G x z ∨ (joint G x y).card ≠ 9

theorem probStar_listFailure_le : probStar G (fun s : Star 4 V => ListFailure G s.red (s.blue 0) (s.blue 1)) ≤
    probStar G (Ready G) + probStar G (InternalBad G (b := 4)) := by
  refine (probStar_mono G (Q := fun s => Ready G s ∨ InternalBad G s) ?_).trans (probStar_or_le ..)
  intro s hf; by_cases hb : InternalBad G s
  · exact Or.inr hb
  · have hc (u : Fin 4) : (joint G s.red (s.blue u)).card = 9 := by
      by_contra h; exact hb ⟨none,some u,by simp,h⟩
    exact Or.inl (ready_of_nine_ne (hc 0) (hc 1) (hf.resolve_right (not_not.mpr (hc 0))))

theorem prob_not_crossRich_le_normalized (hn : 0 < (Fintype.card V : ℝ))
    (hD : (G.maxDegree : ℝ) ≤ 6 * Real.sqrt (Fintype.card V)) (hZ : (Fintype.card V : ℝ)^2 ≤ Z G) :
    prob G (fun a => ¬CrossRich G a) ≤ (2116 * 36^2) *
      (1/(Fintype.card V : ℝ) + dev G 9/(Fintype.card V : ℝ)^2) := by
  let n : ℝ := Fintype.card V
  have hz : 0 < Z G := (sq_pos_of_pos hn).trans_le hZ
  have hd := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) G.maxDegree) hD 2
  rw [mul_pow, Real.sq_sqrt hn.le] at hd
  have hc : atomCap G ≤ 36/n := calc
    _ ≤ (6^2*n)/n^2 := div_le_div₀ (by dsimp [n]; positivity) hd (sq_pos_of_pos hn) hZ
    _ = _ := by dsimp only [n]; field_simp; norm_num
  calc
    _ ≤ _ := prob_not_crossRich_le G hz
    _ ≤ 2116 * ((n + dev G 9) * (36/n)^2) := by
      gcongr; exacts [add_nonneg hn.le (ready_dev_nonneg G), atomCap_nonneg G]
    _ = _ := by dsimp only [n]; field_simp

theorem probStar_internalBad_le_normalized (b : ℕ) (hn : 0 < (Fintype.card V : ℝ))
    (hD : (G.maxDegree : ℝ) ≤ 6 * Real.sqrt (Fintype.card V)) (hZ : (Fintype.card V : ℝ)^2 ≤ Z G) :
    probStar G (InternalBad G (b := b)) ≤ ((b : ℝ)+1)^2 *
      (6/Real.sqrt (Fintype.card V) + 10*(dev G 9/(Fintype.card V : ℝ)^2)) := by
  refine (probStar_internalBad_le G b).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  let n : ℝ := Fintype.card V
  have ht : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  calc
    _ ≤ (n * (6 * Real.sqrt n) + 10 * dev G 9)/n^2 := div_le_div₀
      (add_nonneg (by positivity) (mul_nonneg (by norm_num) (ready_dev_nonneg G)))
      (add_le_add (mul_le_mul_of_nonneg_left hD hn.le) le_rfl) (sq_pos_of_pos hn) hZ
    _ = 6/Real.sqrt n + 10*(dev G 9/n^2) := by
      field_simp [ht.ne', show n ≠ 0 from hn.ne']; nlinarith only [Real.sq_sqrt hn.le,
        congrArg (fun y : ℝ => n*y) (Real.sq_sqrt hn.le)]

end Host

section Family
variable {I : Type*} {V : I → Type u} [(t : I) → Fintype (V t)] [(t : I) → DecidableEq (V t)]
variable (l : Filter I) (G : (t : I) → SimpleGraph (V t)) [(t : I) → DecidableRel (G t).Adj]
variable (hn : Tendsto (fun t => Fintype.card (V t)) l atTop)
variable (hD : ∀ᶠ t in l, ((G t).maxDegree : ℝ) ≤ 6 * Real.sqrt (Fintype.card (V t)))
variable (hZ : ∀ᶠ t in l, (Fintype.card (V t) : ℝ)^2 ≤ Z (G t))
variable (hv : Tendsto (fun t => dev (G t) 9/(Fintype.card (V t) : ℝ)^2) l (nhds 0))

omit [(t : I) → DecidableEq (V t)] in
include hn in
theorem eventually_sq_le_Z (h : Tendsto (fun t => Z (G t)/(Fintype.card (V t) : ℝ)^2) l (nhds 9)) :
    ∀ᶠ t in l, (Fintype.card (V t) : ℝ)^2 ≤ Z (G t) := by
  filter_upwards [hn.eventually_gt_atTop 0, h.eventually_const_lt (by norm_num : (1 : ℝ) < 9)] with t ht h'
  simpa only [one_mul] using (le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr ht))).mp h'.le

/-- The success-probability form of the GroupWire separation bound. -/
theorem tendsto_prob_separated_of_noGroupWire (r b : ℕ) {R B T : ℕ} {K z : ℝ} (hz : 0 < z)
    (hn' : Tendsto (fun t => Fintype.card (V t)) l atTop)
    (hd : ∀ᶠ t in l, ((G t).maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card (V t)))
    (hl : ∀ᶠ t in l, z*(Fintype.card (V t) : ℝ)^2 ≤ Z (G t))
    (hw' : ∀ᶠ t in l, NoGroupWire R B T (G t)) :
    Tendsto (fun t => prob (G t) (Separated (G t) (r := r) (b := b))) l (nhds 1) := by
  have hs := tendsto_prob_not_separated_of_noGroupWire l G r b hz hn' hd hl hw'
  have hc := (tendsto_const_nhds (x := (1 : ℝ))).sub hs
  rw [sub_zero] at hc
  apply hc.congr'
  filter_upwards [hn'.eventually_gt_atTop 0,hl] with t h ht
  have hpos := (mul_pos hz (sq_pos_of_pos (Nat.cast_pos.mpr h))).trans_le ht
  rw [prob_not (G t) hpos]; ring

include hn hD hZ hv

theorem tendsto_prob_not_crossRich : Tendsto (fun t => prob (G t) (fun a => ¬CrossRich (G t) a)) l (nhds 0) := by
  have ho : Tendsto (fun t => 1/(Fintype.card (V t) : ℝ)) l (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  refine squeeze_zero' (.of_forall fun _ => prob_nonneg ..) ?_ (by simpa only [add_zero, mul_zero] using (ho.add hv).const_mul (2116*36^2))
  filter_upwards [hn.eventually_gt_atTop 0,hD,hZ] with t hp hd hz using
    prob_not_crossRich_le_normalized (G t) (Nat.cast_pos.mpr hp) hd hz

/-- Cross failures still vanish after conditioning on any event of uniformly
positive probability. In particular this applies on any putative positive-
readiness subsequence when conditioning on all groups being ready. -/
theorem tendsto_cond_not_crossRich (P : (t : I) → Sample 23 4 (V t) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ᶠ t in l, δ ≤ prob (G t) (P t)) :
    Tendsto (fun t => prob (G t) (fun a => P t a ∧ ¬CrossRich (G t) a) / prob (G t) (P t)) l (nhds 0) := by
  have h := (tendsto_prob_not_crossRich l G hn hD hZ hv).div_const δ
  refine squeeze_zero' (.of_forall fun _ => div_nonneg (prob_nonneg ..) (prob_nonneg ..)) ?_ (by simpa using h)
  filter_upwards [hP] with t ht using div_le_div₀ (prob_nonneg ..) (prob_mono _ fun _ ha => ha.2) hδ ht

theorem tendsto_probStar_internalBad (b : ℕ) :
    Tendsto (fun t => probStar (G t) (InternalBad (G t) (b := b))) l (nhds 0) := by
  have ho : Tendsto (fun t => 6/Real.sqrt (Fintype.card (V t))) l (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  refine squeeze_zero' (.of_forall fun _ => probStar_nonneg ..) ?_
    (by simpa using (ho.add (hv.const_mul 10)).const_mul (((b : ℝ)+1)^2))
  filter_upwards [hn.eventually_gt_atTop 0,hD,hZ] with t hp hd hz using
    probStar_internalBad_le_normalized (G t) b (Nat.cast_pos.mpr hp) hd hz

/-- Simultaneous internal tests over every group of the whole sample. -/
theorem tendsto_prob_any_internalBad (r b : ℕ) :
    Tendsto (fun t => prob (G t) (fun a : Sample r b (V t) => ∃ i, InternalBad (G t) (a i))) l (nhds 0) := by
  have h := (tendsto_probStar_internalBad l G hn hD hZ hv b).const_mul (r : ℝ)
  refine squeeze_zero' (.of_forall fun _ => prob_nonneg ..) ?_ (by simpa using h)
  filter_upwards [hn.eventually_gt_atTop 0,hZ] with t hp hz
  have hz' := (sq_pos_of_pos ((Nat.cast_pos.mpr hp : (0 : ℝ) < Fintype.card (V t)))).trans_le hz
  simpa only [Fintype.card_fin] using (prob_le_card_mul (G t) (fun i (a : Sample r b (V t)) => InternalBad (G t) (a i))
    (fun _ h' => h') fun i => (prob_one (G t) hz' i (InternalBad (G t))).le)

variable (hw : ∀ᶠ t in l, NoGroupWire 23 4 1000 (G t)) (hr : ∀ᶠ t in l, NoReadySample (G t))
include hw hr

theorem tendsto_probStar_ready : Tendsto (fun t => probStar (G t) (Ready (G t))) l (nhds 0) := by
  have hs := tendsto_prob_not_separated_of_noGroupWire l G 23 4 (z := 1) zero_lt_one hn hD (by simpa using hZ) hw
  have hsum := hs.add (tendsto_prob_not_crossRich l G hn hD hZ hv)
  apply Metric.tendsto_nhds.mpr; intro ε hε
  filter_upwards [hr,hsum.eventually_lt_const (show (0 : ℝ)+0 < ε^23 by simpa using pow_pos hε 23)] with t ht ht'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (probStar_nonneg ..)]
  exact lt_of_pow_lt_pow_left₀ 23 hε.le ((ready_pow_le _ ht).trans_lt ht')

theorem tendsto_probStar_listFailure : Tendsto
    (fun t => probStar (G t) (fun s : Star 4 (V t) => ListFailure (G t) s.red (s.blue 0) (s.blue 1))) l (nhds 0) := by
  exact squeeze_zero (fun _ => probStar_nonneg ..) (fun t => probStar_listFailure_le (G t)) (by
    simpa using (tendsto_probStar_ready l G hn hD hZ hv hw hr).add (tendsto_probStar_internalBad l G hn hD hZ hv 4))

end Family
end NonFano.StarTest
