import Submission.RemoteGeom
import Submission.FarStage
import Submission.FarAbsorb
import Submission.FarWeight

/-!
# Remote charges on an aligned ladder

The geometric products only see active factors. With no stage padding, the ladder's
`money` estimate bounds both a factor's tag exponent and its guard itself, giving a
single quadratic log-charge bound even for far-separated windows. The period and
window statements do not depend on the choice of lag or on padding.
-/

namespace Erdos66.Schedule.Ladder.Aligned

open Geom Filter

variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c lag : ℕ} {A : Geom.Layout}

section Calendar
variable {pad : Bool} {S : Ladder P a r F c pad} (H : S.Aligned lag A)
include H

/-- Both active windows are well formed, and their two endpoints move in order. -/
theorem windows {s t : ℕ} (hst : s ≤ t) : Remote.Windows A s t := by
  refine ⟨H.lo_le_hi s, H.lo_le_hi t, ?_, ?_⟩
  · rw [H.lo_eq]; exact Nat.succ_le_succ (S.W.bottom_mono hst)
  · rw [H.hi_eq]; exact Nat.succ_le_succ hst

theorem boost_eq (u : ℕ) : Remote.boost A S.p u = S.boost u := by
  simp only [Remote.boost, Remote.span, Ladder.boost, H.lo_eq, H.hi_eq]

theorem C_eq (u : ℕ) : Remote.C A u = S.B u := H.period u

theorem D_eq (u : ℕ) : Remote.D A u = S.D u := H.bottom u

theorem radix_eq (f : ℕ) : A.M f = (S.p f * S.R f)^2 := congrFun H.m_eq f

theorem active_le {u f : ℕ} (hf : A.Active u f) : f ≤ u := by
  have ht := hf.2
  rw [H.hi_eq] at ht
  exact Nat.le_of_lt_succ ht

theorem window_length (u : ℕ) : A.hi u - A.lo u = S.W.m u := by
  rw [H.hi_eq, H.lo_eq]
  dsimp only [start, topEnd]
  have := S.W.cut u
  omega

/-- Truncated subtraction also covers disjoint windows: they cost zero overlap digits. -/
theorem overlap_length_le {s t j : ℕ} (hst : s ≤ t) (htj : t ≤ j) :
    A.hi s - A.lo t ≤ S.W.m j := calc
  _ ≤ A.hi t - A.lo t := Nat.sub_le_sub_right (H.windows hst).hi _
  _ = S.W.m t := H.window_length t
  _ ≤ _ := S.W.length_mono htj

/-- The overlap cost is a width cost, not one of the three squared charges. -/
theorem ov_four_le_width {s t j : ℕ} (hst : s ≤ t) (htj : t ≤ j)
    (hk : 8 ≤ S.k j) (hl : 8 ≤ Real.log (S.k j)) :
    Remote.ov A s t Remote.four ≤ Far.width (S.k j) := by
  have he := (H.overlap_length_le hst htj).trans (S.W.width_cap hk hl)
  have hw := he.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.le_succ _) 2))
  simpa only [Remote.ov, Remote.span, Remote.four, Finset.prod_const, Nat.card_Ico, Far.width]
    using Nat.pow_le_pow_right (by decide : 0 < 4) hw

/-- One cutoff on the target stage works for every earlier pair of windows. -/
theorem eventually_ov_four_le_width : ∀ᶠ j : ℕ in atTop, ∀ s t : ℕ, s ≤ t → t ≤ j →
    Remote.ov A s t Remote.four ≤ Far.width (S.k j) := by
  have hlog := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp S.W.divergent)
  filter_upwards [S.W.divergent.eventually_ge_atTop 8, hlog.eventually_ge_atTop 8] with j hk hl
  exact fun _ _ hst htj => H.ov_four_le_width hst htj hk hl

/-- A factored selector estimate on an actual key. Before the first shell the
anchor has zero selector probability; in every later shell its period fits twice. -/
theorem keyProb_le_of_stage {s x n u : ℕ} (hlag : 0 < lag) (hs : A.stage x = s)
    (hxn : x ≤ n) (hux : u ≤ 2*x) (hu : 0 < u) :
    (S.keyProb lag A (A.key x) : ℝ) ≤ (Remote.boost A S.p s : ℝ) *
      (2 * Real.sqrt (Real.log ((n:ℝ)+1) / (u:ℝ))) := by
  rw [Layout.key, hs, H.boost_eq]
  by_cases hcut : S.B lag ≤ x
  · have hs' : S.occ lag x = s := by simpa only [H.stage_eq] using hs
    have hb : 2*S.B s ≤ S.B (s+lag) := by
      by_contra! hlt
      exact (S.B_strict (show s < s+lag by omega)).ne'
        (Nat.eq_of_dvd_of_lt_two_mul (S.B_pos _).ne' (S.B_dvd_B (by omega)) hlt)
    exact (S.keyProb_keyAt_le_factored H hxn (hb.trans ((S.occ_eq_iff hcut).1 hs').1) hux hu).trans_eq
      (by ring)
  · have ha : S.anchor s x < S.B lag := (S.anchor_le s x).trans_lt (lt_of_not_ge hcut)
    rw [S.prob_keyAt H]
    simp only [probAt, if_pos ha]
    positivity

/-- Ready-made selector input for an arbitrary subpool of the actual ordered dyad.
The two unboosted scales are `u` and `n`. No startup or nonemptiness premise is needed. -/
theorem selectorBound_dyad {s t n u : ℕ} {X : Finset Remote.Pair}
    (hlag : 0 < lag) (hst : s < t) (hX : X ⊆ Remote.dyad A s t n u) :
    Remote.SelectorBound A S.p s t (S.keyProb lag A) X
      (2 * Real.sqrt (Real.log ((n:ℝ)+1) / (u:ℝ)))
      (2 * Real.sqrt (Real.log ((n:ℝ)+1) / (n:ℝ))) := by
  refine ⟨by positivity, by positivity, ?_⟩
  intro z hz
  obtain ⟨he, hu, hz'⟩ := Remote.mem_dyad.mp (hX hz)
  obtain ⟨hsum, hs, ht, _, _⟩ := A.mem_edges.mp he
  have hm : Monotone A.stage := by rw [H.stage_eq]; exact S.occ_mono lag
  have hxy : z.1 < z.2 := by
    by_contra! hyx
    have := hm hyx
    omega
  exact ⟨H.keyProb_le_of_stage hlag hs (by omega) (by omega) (by omega),
    H.keyProb_le_of_stage hlag ht (by omega) (by omega) (by omega)⟩

end Calendar

section Pure
variable {S : Ladder P a r F c false} (H : S.Aligned lag A)
include H

/-- Finite, natural-number bound on all three squared charges. There is no cost
for the gap between the windows and no large-tier or table-cost hypothesis. -/
theorem charges_le_two_pow {s t j : ℕ} (hst : s ≤ t) (htj : t ≤ j) :
    Remote.totalCharge A s t ≤ 2^(24*(j+S.A)^2) ∧
    Remote.oldCharge A s t S.R ≤ 2^(24*(j+S.A)^2) ∧
    Remote.bigCharge A s t S.R ≤ 2^(24*(j+S.A)^2) := by
  let q := j + S.A
  have hq : 1 ≤ q := by dsimp [q]; have := S.offset_ge; omega
  have cap (f : ℕ) (hfj : f ≤ j) : 4*(A.K f)^2*(S.R f)^2 ≤ 2^(6*q) := by
    have hm := S.money f
    have hK : A.K f ≤ 2^q := by
      rw [H.k_eq]; apply Nat.pow_le_pow_right (by decide); dsimp [q]; omega
    have hR : S.R f ≤ 2^q := by
      change r (S.k f) ≤ 2^q
      exact (show r (S.k f) ≤ q by dsimp [q]; omega).trans Nat.lt_two_pow_self.le
    calc
      _ ≤ 4*(2^q)^2*(2^q)^2 := by gcongr
      _ = 2^(2+q*2+q*2) := by simp only [pow_add, pow_mul]; rfl
      _ ≤ 2^(6*q) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc := Remote.charges_le_tier (H.windows hst) S.R_pos (H := 2^(6*q)) (by positivity)
    (fun f hf => cap f (hf.elim (fun h => (H.active_le h).trans (hst.trans htj))
      (fun h => (H.active_le h).trans htj)))
  have len (u : ℕ) (hu : u ≤ j) : A.hi u - A.lo u ≤ q := by
    rw [H.window_length]; dsimp [q]; have := S.W.cut u; omega
  have htier : Remote.tier A s t (2^(6*q)) ≤ 2^(24*q^2) := by
    rw [Remote.tier, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ 6*q*(2*(q+q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.add_le_add (len s (hst.trans htj)) (len t htj)))
      _ = _ := by ring
  exact ⟨hc.1.trans htier, hc.2.1.trans htier, hc.2.2.trans htier⟩

/-- The common real bound, directly usable for the three inputs to `Remote.dyad_gains`. -/
theorem charges_le_exp {s t j : ℕ} (hst : s ≤ t) (htj : t ≤ j) :
    (Remote.totalCharge A s t : ℝ) ≤ Real.exp (24*((j:ℝ)+S.A)^2) ∧
    (Remote.oldCharge A s t S.R : ℝ) ≤ Real.exp (24*((j:ℝ)+S.A)^2) ∧
    (Remote.bigCharge A s t S.R : ℝ) ≤ Real.exp (24*((j:ℝ)+S.A)^2) := by
  have hc := H.charges_le_two_pow hst htj
  have he : ((2^(24*(j+S.A)^2) : ℕ) : ℝ) ≤ Real.exp (24*((j:ℝ)+S.A)^2) := calc
    _ = (2:ℝ)^(24*(j+S.A)^2) := by norm_cast
    _ ≤ (Real.exp 1)^(24*(j+S.A)^2) := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    _ = _ := by simp only [← Real.exp_nat_mul, mul_one, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_add, Nat.cast_ofNat]
  exact ⟨(Nat.cast_le.mpr hc.1).trans he, (Nat.cast_le.mpr hc.2.1).trans he,
    (Nat.cast_le.mpr hc.2.2).trans he⟩

end Pure

section Reserve
variable {S : Ladder P a (tierReserve a r) F c false} (H : S.Aligned lag A)
include H

/-- The older window's label prefix can be read in the newer bottom period. -/
theorem labels_dvd {s t : ℕ} (hst : s ≤ t) : Geom.P A.K (A.hi s) ∣ Remote.D A t := by
  rw [H.labels, H.D_eq]
  exact S.tiered_U_dvd_near (by omega)

theorem copies_eq_ov {s t : ℕ} (hst : s ≤ t) (B : ℕ → ℕ) :
    Remote.copies A s t B = Remote.ov A s t B := by
  simp only [Remote.copies, if_pos (H.labels_dvd hst)]

/-- Multiplicity in the remote probability bound uses the readable-label branch. -/
theorem copies_le_width {s t j : ℕ} (hst : s ≤ t) (htj : t ≤ j)
    (hk : 8 ≤ S.k j) (hl : 8 ≤ Real.log (S.k j)) :
    Remote.copies A s t Remote.four ≤ Far.width (S.k j) := by
  rw [H.copies_eq_ov hst]
  exact H.ov_four_le_width hst htj hk hl

theorem eventually_copies_le_width : ∀ᶠ j : ℕ in atTop, ∀ s t : ℕ, s ≤ t → t ≤ j →
    Remote.copies A s t Remote.four ≤ Far.width (S.k j) := by
  filter_upwards [H.eventually_ov_four_le_width] with j hj s t hst htj
  rw [H.copies_eq_ov hst]
  exact hj s t hst htj

end Reserve

end Erdos66.Schedule.Ladder.Aligned
