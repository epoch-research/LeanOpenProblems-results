import Submission.Schedule
import Submission.SeamGeom
import Submission.Kernel

/-! # Stage map, aligned conditional density, and selector probabilities -/

namespace Erdos66.Schedule.Ladder

open Filter Finset Topology

variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable (S : Schedule.Ladder P a r F c pad)

/-- The index of the half-open shell, or 0 below the first shell. -/
noncomputable def occ (lag n : ℕ) : ℕ :=
  if h : S.B lag ≤ n then (S.stage_unique lag n h).exists.choose else 0

theorem occ_spec {lag n : ℕ} (hn : S.B lag ≤ n) :
    S.B (S.occ lag n + lag) ≤ n ∧ n < S.B (S.occ lag n + lag + 1) := by
  simpa only [occ, dif_pos hn] using (S.stage_unique lag n hn).exists.choose_spec

theorem occ_eq_iff {lag n t : ℕ} (hn : S.B lag ≤ n) :
    S.occ lag n = t ↔ S.B (t+lag) ≤ n ∧ n < S.B (t+lag+1) :=
  ⟨fun h => h ▸ S.occ_spec hn, fun h => (S.stage_unique lag n hn).unique (S.occ_spec hn) h⟩

theorem occ_eq_iff' {lag n t : ℕ} : S.occ lag n = t ↔
    (t = 0 ∨ S.B (t+lag) ≤ n) ∧ n < S.B (t+lag+1) := by
  by_cases hn : S.B lag ≤ n
  · rw [S.occ_eq_iff hn]; aesop
  · have ht : ¬ S.B (t+lag) ≤ n := fun h => hn ((S.B_strict.monotone (Nat.le_add_left _ _)).trans h)
    have hu : n < S.B (t+lag+1) := (lt_of_not_ge hn).trans_le (S.B_strict.monotone (by omega))
    simp only [occ, dif_neg hn, ht, or_false, hu, and_true, eq_comm (a := 0)]

theorem occ_mono (lag : ℕ) : Monotone (S.occ lag) := by
  intro n m hnm
  by_cases hn : S.B lag ≤ n
  · have hn' := S.occ_spec hn
    have hm' := S.occ_spec (hn.trans hnm)
    by_contra! h
    have H : S.B (S.occ lag m + lag + 1) ≤ S.B (S.occ lag n + lag) :=
      S.B_strict.monotone (by omega)
    omega
  · simp [occ, hn]

theorem tendsto_occ (lag : ℕ) : Tendsto (S.occ lag) atTop atTop := by
  refine tendsto_atTop.2 fun t => (eventually_ge_atTop (S.B (t+lag))).mono fun n hn => ?_
  have hs : S.occ lag (S.B (t+lag)) = t :=
    (S.occ_eq_iff (S.B_strict.monotone (Nat.le_add_left _ _))).2 ⟨le_rfl, S.B_strict (Nat.lt_succ_self _)⟩
  exact hs ▸ S.occ_mono lag hn

/-- Window endpoints for the zero-based positional layout. -/
def start (t : ℕ) : ℕ := S.W.b t + 1

omit S in
/-- Exclusive upper endpoint independent of the ladder. -/
def topEnd (t : ℕ) : ℕ := t+1

/-- Inverse raw density in the active factors. -/
def boost (t : ℕ) : ℕ := ∏ f ∈ Ico (S.start t) (topEnd t), S.p f

theorem boost_pos (t : ℕ) : 0 < S.boost t := prod_pos fun i _ => S.p_pos i

theorem boost_sq_le (t : ℕ) : S.D t * S.boost t ^ 2 ≤ S.B t := by
  have hb : S.W.b t ≤ t := Nat.sub_le ..
  have he : S.D t * (∏ f ∈ Ico (S.start t) (topEnd t), S.M f) = S.B t := by
    rw [S.product_formula t, show S.D t = ∏ f ∈ range (S.start t), S.M f from S.product_formula _]
    exact prod_range_mul_prod_Ico _ (by dsimp [start, topEnd]; omega)
  rw [← he, boost, ← prod_pow]
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod'
  intro i hi
  apply Nat.pow_le_pow_left
  have hr : 0 < S.R i := by exact S.R_pos i
  nlinarith only [Nat.mul_le_mul_left (S.p i) (show 1 ≤ S.R i by omega)]

/-- Bottom of the complete period through a summand. -/
def anchor (t x : ℕ) : ℕ := x/S.B t*S.B t

theorem anchor_le (t x : ℕ) : S.anchor t x ≤ x := Nat.div_mul_le_self ..

theorem lt_anchor_add (t x : ℕ) : x < S.anchor t x + S.B t := by
  have h := Nat.mod_lt x (S.B_pos t)
  have hm := Nat.mod_add_div x (S.B t)
  simp only [anchor, mul_comm (x / S.B t)]; omega

/-- For `n ≥ cutoff`, the beginning of its own sampling cell is also ≥ cutoff. -/
theorem anchor_ge_of_divides {t n x : ℕ} (hd : S.B t ∣ n) (hn : n ≤ x) : n ≤ S.anchor t x := by
  rw [← Nat.div_mul_cancel hd]
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right hn)

/-- Alignment of an arbitrary cumulative-gate Layout with a scheduled ladder. -/
structure Aligned (lag : ℕ) (A : Geom.Layout) : Prop where
  m_eq : A.M = S.M
  k_eq : A.K = S.K
  lo_eq : A.lo = S.start
  hi_eq : A.hi = topEnd
  stage_eq : A.stage = S.occ lag

variable {S} {A : Geom.Layout} {lag : ℕ}
namespace Aligned
variable (H : S.Aligned lag A)
include H

lemma period (s : ℕ) : Geom.P A.M (A.hi s) = S.B s := by
  rw [H.m_eq,H.hi_eq]; exact (S.product_formula _).symm

lemma bottom (s : ℕ) : Geom.P A.M (A.lo s) = S.D s := by
  rw [H.m_eq,H.lo_eq]; exact (S.product_formula _).symm

lemma labels (s : ℕ) : Geom.P A.K (A.hi s) = S.U s := by rw [H.k_eq,H.hi_eq]; rfl

lemma lo_le_hi (t : ℕ) : A.lo t ≤ A.hi t := by
  rw [H.lo_eq,H.hi_eq]; exact Nat.succ_le_succ (Nat.sub_le ..)

/-- The shell is constant on quotients by its period. -/
lemma stage_stable {t x y : ℕ} (hxy : x / Geom.P A.M (A.hi t) = y / Geom.P A.M (A.hi t)) :
    A.stage x = t ↔ A.stage y = t := by
  rw [H.period t] at hxy
  have hl (m : ℕ) (hm : t ≤ m) : S.B m ≤ x ↔ S.B m ≤ y := by
    obtain ⟨d,hd⟩ := S.B_dvd_B hm
    rw [hd, Nat.mul_comm (S.B t), ← Nat.le_div_iff_mul_le (S.B_pos _), hxy,
      Nat.le_div_iff_mul_le (S.B_pos _)]
  simp only [H.stage_eq, occ_eq_iff', ← not_le, hl (t+lag) (by omega), hl (t+lag+1) (by omega)]

end Aligned

variable (S)
/-- Raw probabilities of selecting all numbers with a given visible high cell. -/
noncomputable def probAt (t y : ℕ) : unitInterval :=
  ⟨if y < S.B lag then 0 else min 1 (Kernel.ρ y * S.boost t), by
    split_ifs
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨le_min zero_le_one (mul_nonneg (Kernel.rho_nonneg _) (Nat.cast_nonneg _)), min_le_left ..⟩⟩

/-- Probability on genuine keys, including those not hit by any vertex. -/
noncomputable def keyProb (lag : ℕ) (A : Geom.Layout) (v : Geom.Layout.Key) : unitInterval :=
  S.probAt (lag := lag) v.stage (v.top / (S.B v.stage / Geom.P A.M (A.highEd v.stage))*S.B v.stage)

theorem prob_keyAt (H : S.Aligned lag A) (t x : ℕ) :
    S.keyProb lag A (A.keyAt t x) = S.probAt (lag := lag) t (S.anchor t x) := by
  unfold keyProb Geom.Layout.keyAt anchor
  congr 2
  rw [Nat.div_div_eq_div_mul]
  have hd : Geom.P A.M (A.highEd t) ∣ S.B t := H.period t ▸ Geom.P_dvd (by
    exact sup_le (H.lo_le_hi t) (Nat.sub_le ..) : A.highEd t ≤ A.hi t)
  rw [Nat.mul_div_cancel' hd]

theorem coe_probAt_le (t y : ℕ) : (S.probAt (lag := lag) t y : ℝ) ≤ Kernel.ρ y * S.boost t := by
  unfold probAt; split_ifs
  · exact mul_nonneg (Kernel.rho_nonneg _) (Nat.cast_nonneg _)
  · exact min_le_right ..

end Erdos66.Schedule.Ladder
