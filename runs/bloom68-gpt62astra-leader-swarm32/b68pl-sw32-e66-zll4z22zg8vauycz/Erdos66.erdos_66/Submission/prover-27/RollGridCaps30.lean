import Submission.RollBudget30
import Submission.Control

/-! # Actual window entropy on a selected clock

Uses only the named, finite lookback from the grid's `neighbor_envelope`; no global cost bounds on
old palettes are needed. `uniform` gives one bound over every set of at most `d+2` factors in the
recent range. This includes two neighboring walls and the active wall of every non-tiny old epoch.
-/
namespace Erdos66.Roll.Budget30
open Finset Filter Real
open scoped BigOperators Topology

lemma stageGood_admissible (a : ℕ) : Test.admissible (stageGood a) :=
  Eventually.of_forall fun d => eventually_stageGood a d

/-- Structural fields supplied by `World9` before its final nested budget test is chosen. -/
structure Envelope (M : Model) (d j : ℕ → ℕ) (a : ℕ) : Prop where
  width_mono : Monotone d
  left_eq : ∀ t, M.left t = t - d t
  localCap : ∀ t c, t - 6*d t - 10 ≤ c → c ≤ t+1 →
    M.k c ≤ Kmax (j t) ∧ M.b c ≤ Bmax (j t) ∧ M.palette c ^ Hmin (j t) ≤ M.p c^a

variable {M : Model} {d j : ℕ → ℕ} {a : ℕ}

private lemma Upos (t : ℕ) : 0 < M.U t := by
  induction t with
  | zero => exact M.seed_pos
  | succ t ih => exact Nat.mul_pos ih (Nat.pow_pos (Nat.mul_pos (M.b_pos t) (M.prime_p t).pos))

private lemma Umono : Monotone M.U := by
  apply monotone_nat_of_le_succ
  intro t
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos (M.b_pos t) (M.prime_p t).pos))

lemma logU_le_logN {u t : ℕ} (hut : u ≤ t) : Real.log (M.U u) ≤ Real.log (M.N t) := by
  apply Real.log_le_log (by exact_mod_cast Upos u)
  exact_mod_cast (Umono hut).trans (Nat.le_mul_of_pos_right _ (Upos (M.left t)))

lemma widthDepth_le {J s : ℕ} (h : J-2 ≤ s) : Hmin J ≤ 2^(s+s/2+2) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

lemma depth_to_factor {P p a H H' : ℕ} (hp : 0 < P) (hHH' : H ≤ H') (hb : P^H' ≤ p^a) :
    P^H ≤ p^a := (Nat.pow_le_pow_right hp hHH').trans hb

/-- Full output, uniform in recent indices, in the number of common fields, and in label sizes.
Both tag and micro costs are expressed in the logarithmic scale of the target epoch. -/
lemma Envelope.uniform (W : Envelope M d j a) (hSat : M.meets d j (stageGood a)) :
    ∀ᶠ t : ℕ in atTop, ∀ C : Finset ℕ,
      C ⊆ Ico (t - 6*d t - 10) t → C.card ≤ d t + 2 →
      Real.log (tagCap M C) ≤ Real.log (M.N t)/depthPenalty (d t) ∧
        ∀ k ≤ Kmax (j t), Real.log (∏ c ∈ C, profileFactor M c k : ℕ) ≤
          Real.log (M.N t)/depthPenalty (d t) := by
  have h := Model.meets_self hSat (fun t => Real.log (M.N t)) (Eventually.of_forall
    fun t => logU_le_logN (M:=M) (u:=t-6*d t-10) (t:=t) (by omega))
  filter_upwards [h] with t ht
  intro C hC hc
  have he {c : ℕ} (h : c ∈ C) := Finset.mem_Ico.mp (hC h)
  have hcap {c : ℕ} (h : c ∈ C) := W.localCap t c (he h).1 ((he h).2.le.trans (Nat.le_succ t))
  have hc0 : C ⊆ range t := fun c h => mem_range.mpr (he h).2
  have hb : ∀ c ∈ C, M.b c ≤ Bmax (j t) := fun _ h => (hcap h).2.1
  have hp : ∀ c ∈ C, M.palette c ^ Hmin (j t) ≤ M.p c^a := fun _ h => (hcap h).2.2
  refine ⟨stage_tag_log M ht hc0 hc (logU_le_logN le_rfl) hp hb, ?_⟩
  exact fun _ hk => stage_profile_log M ht hc0 hc hk (logU_le_logN le_rfl) hp hb

private lemma wall_subset_window (W : Envelope M d j a) {t r : ℕ}
    (hr : t - 2*d t - 1 ≤ r) (hrt : r ≤ t) :
    M.wall r ⊆ Ico (t - 6*d t - 10) t := by
  intro c hc
  have hv := Finset.mem_Ico.mp hc
  rw [W.left_eq] at hv
  have := W.width_mono hrt
  exact Finset.mem_Ico.mpr (by omega)

private lemma card_wall (W : Envelope M d j a) {t r : ℕ} (hrt : r ≤ t) :
    (M.wall r).card ≤ d t := by
  rw [Model.wall, Nat.card_Ico, W.left_eq]
  have := W.width_mono hrt
  omega

/-- Raw and midremote key counts, including the old endpoints down to the two-window cutoff. -/
lemma Envelope.tag_remote (W : Envelope M d j a) (hSat : M.meets d j (stageGood a)) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, t - 2*d t - 1 ≤ r → r ≤ t →
      Real.log (tagCap M (M.wall r)) ≤ Real.log (M.N t)/depthPenalty (d t) := by
  filter_upwards [W.uniform hSat] with t ht
  intro r hr hrt
  exact (ht (M.wall r) (wall_subset_window W hr hrt) (by have := card_wall W hrt; omega)).1

/-- Direct tag-count estimate for the hypotheses of the stage vertex counts. -/
lemma Envelope.tags (W : Envelope M d j a) (hSat : M.meets d j (stageGood a)) :
    ∀ᶠ t : ℕ in atTop, Real.log (∏ c ∈ M.wall t, M.b c^2 * M.palette c : ℕ) ≤
      Real.log (M.N t)/(200*((d t:ℝ)+2)^10) := by
  filter_upwards [W.tag_remote hSat] with t ht
  simpa only [tagCap, depthPenalty, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    using ht t (by omega) le_rfl

/-- Entropy of the recent adjacent-wall union. The exact lower-endpoint relation need not be
unfolded by consumers of this lemma: it suffices that their common fields live in that union. -/
lemma Envelope.micro (W : Envelope M d j a) (hSat : M.meets d j (stageGood a)) :
    ∀ᶠ t : ℕ in atTop, ∀ r s : ℕ, t-1 ≤ min r s → max r s ≤ t →
      ∀ C ⊆ M.wall r ∪ M.wall s,
      Real.log (∏ c ∈ C, profileFactor M c (max (M.k r) (M.k s)) : ℕ) ≤
        Real.log (M.N t)/depthPenalty (d t) := by
  filter_upwards [W.uniform hSat] with t ht
  intro r s hl hu C hC
  have hr := max_le_iff.mp hu
  have hmin := le_min_iff.mp hl
  have hdr := W.width_mono hr.1
  have hds := W.width_mono hr.2
  have hFin : M.wall r ∪ M.wall s ⊆ Ico (t - d t - 1) t := by
    intro c h
    rcases Finset.mem_union.mp h with h'|h'
    · have hz := Finset.mem_Ico.mp h'
      rw [W.left_eq] at hz
      exact Finset.mem_Ico.mpr (by omega)
    · have hz := Finset.mem_Ico.mp h'
      rw [W.left_eq] at hz
      exact Finset.mem_Ico.mpr (by omega)
  have hcount := Finset.card_le_card (hC.trans hFin)
  rw [Nat.card_Ico] at hcount
  have he : C ⊆ Ico (t - 6*d t-10) t := (hC.trans hFin).trans (Ico_subset_Ico_left (by omega))
  apply (ht C he (by omega)).2
  exact max_le ((W.localCap t r (by omega) (by omega)).1) ((W.localCap t s (by omega) (by omega)).1)

end Erdos66.Roll.Budget30
