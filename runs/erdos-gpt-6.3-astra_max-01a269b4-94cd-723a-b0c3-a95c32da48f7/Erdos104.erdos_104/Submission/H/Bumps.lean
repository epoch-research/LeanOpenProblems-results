import Submission.H.Base

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

theorem ask_bdd (Y : Pulse a τ) (j : R) (x r : ℝ) : Bounded Y.s (ask Y j x r) := by
  refine ⟨|r| + 1, by positivity, Eventually.of_forall fun i p _ => ?_⟩
  have h : |tent x r ((Y.p i).b.m p.2)| ≤ |r| + 1 := by
    unfold tent
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by positivity) ((sub_le_self _ (abs_nonneg _)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  unfold ask Pulse.z flag
  split_ifs <;> simp only [one_mul, zero_mul, abs_zero] <;> first | exact h | positivity

private lemma mode_nonneg (i : R) (x r : ℝ) (t : Line z) : 0 ≤ mode i x r t := by
  unfold mode
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- A thick cluster near the center contributes a uniform positive amount
    to a sufficiently wide tent on every line of a different role. -/
private lemma mode_pos {i : R} {m x r p : ℝ} {l : Line z} (hs : Seen z i m)
    (hr : 0 < r) (hx : |m - x| < r / 2) (hl : l.role ≠ i)
    (hg : Rate l (mode i x r) p) : 0 < p := by
  obtain ⟨H, hH⟩ := hs
  let B := a.K * (|H| + |l.b|)
  have hk := zero_lt_one.trans_le a.hk
  have hB : 0 < B + 1 := by unfold B; positivity
  have he : 0 < r / 4 := by positivity
  have hp : 0 < l.θ 0 (B + 1) * p := by
    refine Z.Sum.zero.strict (hg 0 (B + 1) hB) (fun t => ?_) he ((hH _ he).mono ?_)
    · unfold Z.cone
      split
      · exact le_rfl
      · exact mul_nonneg (le_max_left _ _) (mode_nonneg _ _ _ _)
    · rintro t ⟨ha, hi, hb, hm⟩
      have hn : l.role ≠ t.role := by rwa [hi]
      have hiB : |l.inter t| ≤ B := by
        refine (AlignAux.pull (Line.sep hn) _).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
        rw [AlignAux.cross hn]
        exact (abs_sub _ _).trans (add_le_add_left (hb.trans (le_abs_self _)) _)
      have h₁ : 1 ≤ tent 0 (B + 1) (l.inter t) := by
        refine le_max_of_le_right ?_
        rw [sub_zero]
        linarith only [hiB]
      have h₂ : r / 4 ≤ tent x r t.m := by
        refine le_max_of_le_right ?_
        linarith only [abs_sub_le t.m m x, hm, hx]
      rw [zero_add, Z.cone, if_neg hn, mode, if_pos ⟨ha, hi⟩]
      exact h₂.trans (le_mul_of_one_le_left (he.le.trans h₂) h₁)
  exact pos_of_mul_pos_right hp (l.nonneg 0 hB)

private lemma ask_tendsto (i : R) (x r : ℝ) {l t : Line z} (hne : l.role ≠ t.role) :
    Tendsto (fun n => ask Y i x r (parent n) (l.pair t n)) z.U (𝓝 (mode i x r t)) := by
  by_cases hi : t.role = i
  · have hm := (Line.probe hne.symm).active
    by_cases ha : t.Active
    · rw [mode, if_pos ⟨ha, hi⟩]
      refine (tent_cont z.time t.slope x r).congr' ?_
      filter_upwards [t.fixed, hm.mpr ha] with n hf hh
      change (t.seq n, l.seq n) ∈ Y.A (parent n) at hh
      simp [ask, Line.pair, hf, hi, Pulse.z, flag, hh]
    · rw [mode, if_neg (fun h => ha h.1)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ultrafilter.eventually_not.mpr (hm.not.mpr ha)] with n hh
      change (t.seq n, l.seq n) ∉ Y.A (parent n) at hh
      simp [ask, Line.pair, Pulse.z, flag, hh]
  · rw [mode, if_neg (fun h => hi h.2)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [t.fixed] with n hf
    simp [ask, hf, hi]

theorem gates (h : Equipped Y C) (z : Lens Y C F) : Gates z := by
  intro i m hs δ hδ
  obtain ⟨r, hr, hδr⟩ := exists_rat_btwn (half_pos hδ)
  obtain ⟨x, hx, hxm⟩ := exists_rat_btwn (lt_add_of_pos_right m (half_pos hr))
  have hmx : |m - (x : ℝ)| < r / 2 := by
    rw [abs_of_neg (sub_neg.mpr hx)]
    linarith only [hxm]
  obtain ⟨g, hg⟩ := h i x r (by exact_mod_cast hr)
  refine ⟨mode i x r, fun t => ⟨mode_nonneg _ _ _ _, ?_⟩, ?_⟩
  · intro ht
    unfold mode at ht
    split at ht
    · next ha =>
        refine ⟨ha.1, ha.2, ?_⟩
        have hb : |t.m - (x : ℝ)| < r := by
          by_contra! hn
          exact ht (max_eq_left (sub_nonpos.mpr hn))
        rw [abs_sub_comm] at hmx
        linarith only [abs_sub_le t.m (x : ℝ) m, hb, hmx, hδr, hr]
    · exact (ht rfl).elim
  · intro l _ hl
    have hp : Rate l (mode i x r) (mean l g) :=
      link hg _ (fun _ hne => ask_tendsto _ _ _ hne)
    exact ⟨mean l g, mode_pos hs hr hmx hl hp, hp⟩

end Erdos104.H
