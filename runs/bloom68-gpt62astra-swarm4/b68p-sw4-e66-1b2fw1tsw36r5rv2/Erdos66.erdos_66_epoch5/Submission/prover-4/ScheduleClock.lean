import FormalConjecturesUtil

/-! # Slow integer clocks and one-step sliding windows

The clock below may wait for *any* finite threshold before each promotion.
Even on `[s,2s+c]` at most one promotion occurs. We run it on the **window
length**, not the tier: both ends of the window then move by zero or one,
including at a tier change.
-/

namespace Erdos66.Schedule
open Filter

/-- Inverse on integer intervals: the last start time not exceeding `j`. -/
def phase (start : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.findGreatest (fun q ↦ start q ≤ j) j

theorem phase_spec {start : ℕ → ℕ} (h0 : start 0 = 0) (j : ℕ) :
    start (phase start j) ≤ j :=
  Nat.findGreatest_spec (P := fun q ↦ start q ≤ j) (Nat.zero_le j) (by simp [h0])

theorem le_phase_iff {start : ℕ → ℕ} (h0 : start 0 = 0) (hs : StrictMono start)
    {q j : ℕ} : q ≤ phase start j ↔ start q ≤ j :=
  ⟨fun h ↦ (hs.monotone h).trans (phase_spec h0 j),
    fun h ↦ Nat.le_findGreatest ((hs.id_le q).trans h) h⟩

theorem lt_start_succ {start : ℕ → ℕ} (h0 : start 0 = 0) (hs : StrictMono start)
    (j : ℕ) : j < start (phase start j + 1) :=
  lt_of_not_ge fun h ↦ Nat.not_succ_le_self _ ((le_phase_iff h0 hs).2 h)

theorem phase_mono (start : ℕ → ℕ) : Monotone (phase start) :=
  fun _ _ h ↦ Nat.findGreatest_mono (fun _ h' ↦ h'.trans h) h

theorem phase_step {start : ℕ → ℕ} (h0 : start 0 = 0) (hs : StrictMono start) (j : ℕ) :
    phase start (j+1) ≤ phase start j + 1 := by
  by_contra! h
  have h' := (le_phase_iff h0 hs).1 (show phase start j + 1 + 1 ≤ phase start (j+1) from h)
  have hg : start (phase start j + 1) < start (phase start j + 1 + 1) := hs (Nat.lt_succ_self _)
  have := lt_start_succ h0 hs j
  omega

theorem phase_atTop {start : ℕ → ℕ} (h0 : start 0 = 0) (hs : StrictMono start) :
    Tendsto (phase start) atTop atTop :=
  tendsto_atTop.2 fun q ↦ (eventually_ge_atTop (start q)).mono fun _ h ↦ (le_phase_iff h0 hs).2 h

private def starts (F : ℕ → ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => max (F (q+1)) (2 * starts F c q + c + 1)

private theorem starts_strict (F : ℕ → ℕ) (c : ℕ) : StrictMono (starts F c) := by
  apply strictMono_nat_of_lt_succ
  intro q
  exact lt_of_lt_of_le (by omega : starts F c q < 2 * starts F c q + c + 1) (le_max_right ..)

/-- An arbitrarily slow surjective staircase, with one-step control even on a
whole doubling interval plus a fixed lookahead. Finite data `F` need not be monotone. -/
theorem exists_slow_clock (F : ℕ → ℕ) (c : ℕ) :
    ∃ m : ℕ → ℕ, Monotone m ∧ Tendsto m atTop atTop ∧
      (∀ j, m (j+1) ≤ m j + 1) ∧ (∀ j, m (2*j+c) ≤ m j + 1) ∧
      ∀ j, m j ≠ 0 → F (m j) ≤ j := by
  let s := starts F c
  have h0 : s 0 = 0 := rfl
  have hs := starts_strict F c
  refine ⟨phase s, phase_mono _, phase_atTop h0 hs, phase_step h0 hs, ?_, ?_⟩
  · intro j
    by_contra! h
    have hu := (le_phase_iff h0 hs).1 (show phase s j + 1 + 1 ≤ phase s (2*j+c) from h)
    have hv := lt_start_succ h0 hs j
    have hw : 2*s (phase s j + 1) + c + 1 ≤ s (phase s j + 1 + 1) := le_max_right ..
    omega
  · intro j hj
    have h := phase_spec h0 j
    cases he : phase s j with
    | zero => exact (hj he).elim
    | succ q => exact (le_max_left ..).trans (he ▸ h)

/-- First window length in tier `k`. The gap is filled one unit at a time. -/
noncomputable def widthStart (k : ℕ) : ℕ := 2*k*(⌊Real.log ((k:ℝ)+1)⌋₊+1)

private theorem width_zero : widthStart 0 = 0 := by simp [widthStart]

private theorem width_strict : StrictMono widthStart := by
  intro a b hab
  have h : Real.log ((a:ℝ)+1) ≤ Real.log ((b:ℝ)+1) := by gcongr
  unfold widthStart
  exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.succ_le_succ (Nat.floor_mono h)) (by omega)

/-- Binning window lengths into tiers, made positive even during startup. -/
noncomputable def bin (m : ℕ) : ℕ := max 1 (phase widthStart m)

private theorem bin_mono : Monotone bin := fun _ _ h ↦ max_le_max_left _ (phase_mono _ h)

private theorem bin_step (m : ℕ) : bin (m+1) ≤ bin m + 1 := by
  have := phase_step width_zero width_strict m
  unfold bin
  omega

private theorem bin_atTop : Tendsto bin atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ le_max_right ..) (phase_atTop width_zero width_strict)

/-- Explicit uniform bounds, with slack on the long-window side. -/
theorem bin_bounds (m : ℕ) (hk : 8 ≤ bin m) (hl : 8 ≤ Real.log (bin m)) :
    2*(bin m : ℝ)*Real.log (bin m) ≤ m ∧ (m:ℝ) ≤ 3*(bin m : ℝ)*Real.log (bin m) := by
  let k := bin m
  have he : k = phase widthStart m := by dsimp [k, bin] at *; omega
  have h₁ : widthStart k ≤ m := he ▸ phase_spec width_zero m
  have h₂ : m ≤ widthStart (k+1) := he ▸ (lt_start_succ width_zero width_strict m).le
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  change 8 ≤ Real.log (k:ℝ) at hl
  change 2*(k:ℝ)*Real.log k ≤ m ∧ (m:ℝ) ≤ 3*(k:ℝ)*Real.log k
  constructor
  · have h := Nat.lt_floor_add_one (Real.log ((k:ℝ)+1))
    have hklog : Real.log (k:ℝ) ≤ Real.log ((k:ℝ)+1) := Real.log_le_log (by linarith) (by linarith)
    calc
      _ ≤ 2*(k:ℝ)*((⌊Real.log ((k:ℝ)+1)⌋₊:ℝ)+1) := by gcongr; linarith
      _ = (widthStart k : ℝ) := by simp [widthStart]
      _ ≤ _ := by exact_mod_cast h₁
  · have hx : Real.log ((k:ℝ)+1+1) ≤ Real.log k + 1 := calc
      _ ≤ Real.log (k*2 : ℝ) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ _ := by rw [Real.log_mul (by positivity) (by norm_num)]; linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
    have hf := Nat.floor_le (Real.log_nonneg (by linarith : (1:ℝ) ≤ (k:ℝ)+1+1))
    calc
      (m:ℝ) ≤ (widthStart (k+1) : ℝ) := by exact_mod_cast h₂
      _ ≤ 2*((k:ℝ)+1)*(Real.log k+2) := by
        simp only [widthStart, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ ≤ 2*(9/8*(k:ℝ))*(5/4*Real.log k) := by gcongr <;> linarith
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (Real.log_natCast_nonneg k)]

/-- Finite-quantifier interface to the stage calendar. `c` is the lookahead. -/
structure Windows (F : ℕ → ℕ) (c : ℕ) where
  k : ℕ → ℕ
  m : ℕ → ℕ
  positive : ∀ j, 0 < k j
  mono : Monotone k
  divergent : Tendsto k atTop atTop
  step : ∀ j, k (j+1) ≤ k j + 1
  span : ∀ s t, t ≤ 2*s+c → k t ≤ k s + 1
  budget : ∀ j, F (k j) ≤ max (F 1) j
  short : ∀ j, 2 * m j ≤ j
  length_mono : Monotone m
  length_step : ∀ j, m (j+1) ≤ m j + 1
  width : ∀ j, 8 ≤ k j → 8 ≤ Real.log (k j) →
    2*(k j:ℝ)*Real.log (k j) ≤ m j ∧ (m j:ℝ) ≤ 3*(k j:ℝ)*Real.log (k j)

theorem windows_nonempty (F : ℕ → ℕ) (c : ℕ) : Nonempty (Windows F c) := by
  obtain ⟨m,hm,ht,hstep,hspan,hF⟩ := exists_slow_clock (fun i ↦ max (2*i) (F (bin i))) c
  refine ⟨⟨fun j ↦ bin (m j), m, fun _ ↦ Nat.zero_lt_one.trans_le (le_max_left ..),
    bin_mono.comp hm, bin_atTop.comp ht, fun j ↦ (bin_mono (hstep j)).trans (bin_step _),
    fun s t h ↦ (bin_mono ((hm h).trans (hspan s))).trans (bin_step _), ?_, ?_, hm, hstep,
    fun j ↦ bin_bounds (m j)⟩⟩
  · intro j
    by_cases h : m j = 0
    · simp [h,bin,phase]
    · exact ((le_max_right ..).trans (hF j h)).trans (le_max_right ..)
  · intro j
    by_cases h : m j = 0
    · simp [h]
    · exact (le_max_left ..).trans (hF j h)

variable {F : ℕ → ℕ} {c : ℕ}

/-- `B (W.b j)` is the whole inactive bottom. Active factors are `b j < f ≤ j`. -/
def Windows.b (W : Windows F c) (j : ℕ) := j - W.m j

theorem Windows.cut (W : Windows F c) (j : ℕ) : W.b j + W.m j = j := by
  have := W.short j; unfold Windows.b; omega

theorem Windows.bottom_step (W : Windows F c) (j : ℕ) :
    W.b j ≤ W.b (j+1) ∧ W.b (j+1) ≤ W.b j + 1 := by
  have := W.length_step j; have hm : W.m j ≤ W.m (j+1) := W.length_mono (Nat.le_succ j)
  unfold Windows.b; omega

theorem Windows.bottom_mono (W : Windows F c) : Monotone W.b :=
  monotone_nat_of_le_succ fun j ↦ (W.bottom_step j).1

theorem Windows.half (W : Windows F c) (j : ℕ) : j ≤ 2 * W.b j := by
  have := W.short j; have := W.cut j; omega

/-- Even the two extremes of a window plus lookahead differ by at most one tier. -/
theorem Windows.adjacent (W : Windows F c) {i j t : ℕ} (hi : W.b j ≤ i) (ht : t ≤ j+c) :
    W.k t ≤ W.k i + 1 := W.span i t (by have := W.half j; omega)

theorem Windows.eventually_width (W : Windows F c) :
    ∀ᶠ j in atTop, 2*(W.k j:ℝ)*Real.log (W.k j) ≤ W.m j ∧
      (W.m j:ℝ) ≤ 3*(W.k j:ℝ)*Real.log (W.k j) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp W.divergent)
  filter_upwards [W.divergent.eventually_ge_atTop 8, ht.eventually_ge_atTop 8] with j hj hl
  exact W.width j hj hl

end Erdos66.Schedule
