import Submission.BlockMass12
import Submission.LevelLadder11

/-! # Realizing the delayed schedule and controlling the number of stages
Canonical block endpoints and lookup realize `Mass.Schedule`. Conversely any
`Schedule` with the mass bounds has only subpolynomially many stages in its
log-length. This is useful when summing the conditioned far-star estimates.
-/

open Filter Finset
open scoped Topology
namespace Erdos66.Roll.BlockIndices
open Mass

def starts (g : ℕ → ℕ) (t : ℕ) : ℕ := (range t).sum g

def locate (st : ℕ → ℕ) (i : ℕ) : ℕ := Nat.findGreatest (fun t ↦ st t ≤ i) i

lemma lookup_unique {st : ℕ → ℕ} (hst : StrictMono st) {t i : ℕ}
    (hl : st t ≤ i) (hu : i < st (t+1)) : locate st i = t := by
  refine Nat.findGreatest_eq_iff.mpr ⟨(hst.id_le t).trans hl, fun _ ↦ hl, ?_⟩
  intro r htr _; exact not_le_of_gt (lt_of_lt_of_le hu (hst.monotone htr))

lemma canonical {g : ℕ → ℕ} (gp : ∀ t, 0 < g t) (gm : Monotone g) (gd : ∀ t, g (t+1) ≤ g t+1) :
    Schedule g (starts g) (locate (starts g)) := by
  have hsucc (t) : starts g (t+1) = starts g t + g t := Finset.sum_range_succ ..
  refine ⟨gp,gm,gd,Finset.sum_range_zero _,hsucc,?_⟩
  intro i t hl hu
  apply lookup_unique _ hl hu
  apply strictMono_nat_of_lt_succ
  intro n; rw [hsucc]; exact Nat.lt_add_of_pos_right (gp n)

/-- Full basic schedule with dyadic level thresholds and recent stability. -/
theorem exists_schedule (s h : ℕ) (hs : 0 < s) (T : ℕ → ℝ) :
    ∃ (g st b : ℕ → ℕ) (A : ℝ), Schedule g st b ∧ 1 ≤ A ∧ g 0 = s ∧
      (∀ t, s ≤ g t) ∧ Tendsto g atTop atTop ∧
      (∀ t u, t ≤ u + g t + h → g t ≤ g u + 1) ∧ (∀ t, T (g t) ≤ Mass.w A t) := by
  obtain ⟨g,A,hA,g0,glo,gm,gtop,gd,gr,_,ht⟩ := LevelLadder.exists_level s h hs T
  exact ⟨g,_,_,A,canonical (fun t ↦ hs.trans_le (glo t)) gm gd,hA,g0,glo,gtop,gr,ht⟩

variable {g st b : ℕ → ℕ} {A D : ℝ} {m : ℕ → ℝ}

lemma starts_strict (hs : Schedule g st b) : StrictMono st := by
  apply strictMono_nat_of_lt_succ
  intro t; rw [hs.st_succ]; exact Nat.lt_add_of_pos_right (hs.g_pos t)

lemma locate_interval {st : ℕ → ℕ} (h0 : st 0 = 0) (hs : StrictMono st) (i : ℕ) :
    st (locate st i) ≤ i ∧ i < st (locate st i+1) := by
  have h := Nat.findGreatest_spec (P := fun t ↦ st t ≤ i) (Nat.zero_le i) (show st 0 ≤ i by simp [h0])
  refine ⟨h, ?_⟩
  by_contra! bad
  have hbad := Nat.le_findGreatest (P := fun t ↦ st t ≤ i) ((hs.id_le _).trans bad) bad
  change locate st i + 1 ≤ locate st i at hbad
  omega

lemma block_interval (hs : Schedule g st b) (i : ℕ) : st (b i) ≤ i ∧ i < st (b i+1) := by
  have h := locate_interval hs.st_zero (starts_strict hs) i
  simpa only [hs.block_eq h.1 h.2] using h

lemma block_tendsto (hs : Schedule g st b) : Tendsto b atTop atTop := by
  rw [tendsto_atTop]
  intro n
  filter_upwards [eventually_ge_atTop (st n)] with i hi
  by_contra! hn
  exact (lt_irrefl i) (((block_interval hs i).2.trans_le ((starts_strict hs).monotone hn)).trans_le hi)

lemma level_linear (hs : Schedule g st b) (t : ℕ) : g t ≤ g 0 + t := by
  induction t with
  | zero => simp
  | succ t ih => exact (hs.g_step _).trans (Nat.succ_le_succ ih)

lemma block_end_poly (hs : Schedule g st b) (t : ℕ) : st t ≤ t*(g 0 + t) := by
  induction t with
  | zero => simp [hs.st_zero]
  | succ t ih =>
    rw [hs.st_succ]
    calc
      _ ≤ t*(g 0+t) + (g 0+t) := Nat.add_le_add ih (level_linear hs t)
      _ = (t+1)*(g 0+t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

lemma stage_poly (hs : Schedule g st b) : ∀ᶠ i : ℕ in atTop, i ≤ 4*(b i)^2 := by
  filter_upwards [(block_tendsto hs).eventually_ge_atTop (g 0+1)] with i h
  let t := b i
  have ht : g 0+1 ≤ t := h
  calc
    i ≤ st (t+1) := (block_interval hs i).2.le
    _ ≤ (t+1)*(g 0 + (t+1)) := block_end_poly hs _
    _ ≤ (2*t)*(2*t) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4*(b i)^2 := by dsimp [t]; ring

lemma mass_lower (hs : Schedule g st b) (hm : Bounds b A D m) :
    ∀ᶠ i : ℕ in atTop, (A/2)*2^(b i) ≤ Mass.L m i := by
  filter_upwards [(block_tendsto hs).eventually_ge_atTop 1] with i hi
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show b i ≠ 0 by omega)
  have ub := (L_block_increment hs hm r).1
  have hl := (block_interval hs i).1
  rw [hr] at hl ⊢
  have hr1 : (1:ℝ) ≤ g r := by exact_mod_cast hs.g_pos r
  have hw1 : Mass.w A r ≤ (g r:ℝ) * Mass.w A r := by
    simpa using mul_le_mul_of_nonneg_right hr1 (w_pos hm.A_pos _).le
  rw [pow_succ]; change A*(2:ℝ)^r ≤ _ at hw1
  linarith only [hw1, ub, L_nonneg hm (st r), L_mono hm hl]

/-- The stage index costs less than an arbitrarily small power of log-place. -/
theorem stage_subpower (hs : Schedule g st b) (hm : Bounds b A D m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, (i : ℝ) ≤ (Mass.L m i)^ε := by
  have hE : (1:ℝ) < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  have hP : 0 < (A/2)^ε / 4 := div_pos (Real.rpow_pos_of_pos (half_pos hm.A_pos) _) (by norm_num)
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 hE).eventually_lt_const hP)
  filter_upwards [stage_poly hs, mass_lower hs hm, (block_tendsto hs).eventually h] with i hi hl ht
  have hind : (i:ℝ) ≤ 4*(b i:ℝ)^2 := by exact_mod_cast hi
  rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans hE) _)] at ht
  have hbase : 0 ≤ (A/2)*(2:ℝ)^b i := by have := hm.A_pos; positivity
  calc
    _ ≤ 4*(b i:ℝ)^2 := hind
    _ ≤ (A/2)^ε * ((2:ℝ)^ε)^(b i) := by linarith only [ht]
    _ = ((A/2)*(2:ℝ)^(b i))^ε := by
      rw [Real.mul_rpow (half_pos hm.A_pos).le (by positivity), Real.rpow_pow_comm (by norm_num)]
    _ ≤ _ := Real.rpow_le_rpow hbase hl hε.le

end Erdos66.Roll.BlockIndices
