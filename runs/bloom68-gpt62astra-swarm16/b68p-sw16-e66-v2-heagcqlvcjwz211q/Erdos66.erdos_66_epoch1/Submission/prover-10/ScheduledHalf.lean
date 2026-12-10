import Submission.HalfRows
import Submission.NearCalibration

/-! # Scheduled estimates for the physical near half-rows

`T s n` has the smaller summand's physical stage first. The schedule numbers
its epochs from zero, so *both* coordinates get a `+1` after the near test.
`TStage` makes explicit that this list is constant throughout a target cell.
-/

namespace Erdos66.Stream.ScheduledHalf

open Finset Filter Topology Erdos66.Sliding Erdos66.StreamCal Erdos66.CalibrationSchedule HalfRows

noncomputable section
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- Sorted physical pairs, after testing nearness in the chain indices. -/
def T (n : ℕ) : Finset (ℕ × ℕ) :=
  ((s.nearList n).filter (fun ij ↦ s.hi ij.2 ≤ ij.1)).image (fun ij ↦ (ij.1+1, ij.2+1))

/-- The same physical list, specified without choosing a target in epoch `J`. -/
def TStage (J : ℕ) : Finset (ℕ × ℕ) :=
  ((((range 2) ×ˢ (range 2049)).image (fun de ↦ (J-de.1-de.2, J-de.1))).filter
    (fun ij ↦ s.hi ij.2 ≤ ij.1)).image (fun ij ↦ (ij.1+1, ij.2+1))

theorem T_eq_TStage (n : ℕ) : T s n = TStage s (s.epoch n) := rfl

theorem T_eq_TStage_of_mem_cell (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ) {J n : ℕ}
    (hn : n ∈ (s.config S col).cell (J+1)) : T s n = TStage s J := by
  rw [s.config_cell_succ, mem_Ico] at hn
  rw [T_eq_TStage, s.epoch_eq_of_bounds hn.1 hn.2]

theorem T_at_prefix (J : ℕ) : T s (s.Q J) = TStage s J := by
  rw [T_eq_TStage, s.epoch_eq_of_bounds le_rfl (s.Qmono (Nat.lt_succ_self J))]

theorem mem_T {n : ℕ} {ij : ℕ × ℕ} : ij ∈ T s n ↔
    ∃ i j, (i,j) ∈ s.nearList n ∧ s.hi j ≤ i ∧ (i+1,j+1) = ij := by
  simp only [T, mem_image, mem_filter, Prod.exists, and_assoc]

@[simp] theorem mem_T_succ {n i j : ℕ} : (i+1,j+1) ∈ T s n ↔
    (i,j) ∈ s.nearList n ∧ s.hi j ≤ i := by
  simp [mem_T, Nat.add_right_cancel_iff]

theorem sorted_of_mem_T {n : ℕ} {ij : ℕ × ℕ} (h : ij ∈ T s n) : ij.1 ≤ ij.2 := by
  obtain ⟨i, j, hij, _, rfl⟩ := (mem_T s).mp h
  exact Nat.succ_le_succ (NearCalibration.bounds_of_mem s hij).1

theorem card_T_le (n : ℕ) : (T s n).card ≤ 4098 :=
  card_image_le.trans ((card_filter_le ..).trans (s.card_nearList_le n))

theorem card_TStage_le (J : ℕ) : (TStage s J).card ≤ 4098 := by
  rw [← T_at_prefix s J]
  exact card_T_le s _

/-- Period of the two masks in a *physical* pair (no further shift). -/
def P (C : Configuration) (ij : ℕ × ℕ) : ℕ := place C.B (max (C.hi ij.1) (C.hi ij.2))

/-- The real density correction in `HalfRows.pair_mean_compare`. -/
abbrev D (C : Configuration) (prime : ℕ → ℕ) (i : ℕ) : ℝ := (boost C prime i : ℝ)

theorem D_pos (C : Configuration) {prime : ℕ → ℕ} (hp : ∀ j, 0 < prime j) (i : ℕ) :
    0 < D C prime i := Nat.cast_pos.mpr (prod_pos fun j _ ↦ hp j)

/-- Precisely the final, pointwise `hCal` argument of `HalfRows.pair_mean_compare`. -/
def Calibrated (C : Configuration) (U : Finset (ℕ × ℕ)) (n : ℕ) (p : Key → ℝ)
    (d : ℕ → ℝ) (η : ℝ) : Prop :=
  ∀ ij ∈ nonemptyRows C U n, ∀ a ∈ row C ij.1 ij.2 n,
    |p (C.key ij.1 a) * p (C.key ij.2 (n-a)) / Real.log n - kernel n a * (d ij.1 * d ij.2)| ≤
      η * (kernel n a * (d ij.1 * d ij.2))

/-- The corresponding one-sided `hCal` for `HalfRows.marked_mean_upper`. -/
theorem Calibrated.upper {C : Configuration} {U : Finset (ℕ × ℕ)} {n : ℕ} {p : Key → ℝ}
    {d : ℕ → ℝ} {η : ℝ} (h : Calibrated C U n p d η) :
    ∀ ij ∈ nonemptyRows C U n, ∀ a ∈ row C ij.1 ij.2 n,
      p (C.key ij.1 a) * p (C.key ij.2 (n-a)) / Real.log n ≤
        (1+η) * (kernel n a * (d ij.1 * d ij.2)) := by
  intro ij hij a ha
  rw [add_mul, one_mul]
  linarith only [(abs_le.mp (h ij hij a ha)).2]

private theorem rescale {x b L d η : ℝ} (hd : 0 < d) (h : |x / (d*L) - b| ≤ η*b) :
    |x / L - b*d| ≤ η*(b*d) := by
  have hid : (x / (d*L) - b)*d = x/L - b*d := by
    rw [sub_mul, mul_comm d L, ← div_div, div_mul_cancel₀ _ hd.ne']
  rw [← hid, abs_mul, abs_of_pos hd, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hd.le

variable (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ)
local notation "C" => s.config S col

theorem P_pos (ij : ℕ × ℕ) : 0 < P C ij :=
  place_pos (B := (s.config S col).B) (fun j ↦ Nat.zero_lt_one.trans (s.aug_pos j)) _

/-- Eventually in the target epoch, uniformly over its targets and every point
of every live half-row, the *actual* key weights meet the relative error bound. -/
theorem eventually_hCal (prime : ℕ → ℕ) (cut : ℕ) (hp : ∀ j, 0 < prime j)
    (hslot : ∀ j, prime j ^ 2 ≤ s.augB j) :
    ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S col).cell (J+1),
      Calibrated C (T s n) n (weight C Arch.arc prime cut) (D C prime) (3 * eta s J) := by
  filter_upwards [NearCalibration.normalized_weights s (fun a ↦ (Arch.arc_pos a).le)
    Arch.arc_antitone Arch.scaled_arc_mono Arch.arc_sq_mul_le_one S col prime cut hp hslot]
    with J hJ n hn ij hij a ha
  obtain ⟨i, j, hnear, _, rfl⟩ := (mem_T s).mp (mem_filter.mp hij).1
  obtain ⟨hhalf, ha, hb⟩ := (mem_row C).mp ha
  have hsum : a + (n-a) = n := by omega
  exact rescale (mul_pos (D_pos C hp (i+1)) (D_pos C hp (j+1)))
    (hJ n hn i j hnear a ha (n-a) hb hsum)

/-- The physical period fits below the old end of each left summand interval,
and its fraction of the target is small. This also holds for empty rows. -/
theorem eventually_hPeriod : ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S col).cell (J+1),
    ∀ ij ∈ T s n, P C ij ≤ lo C ij.1 ij.2 n ∧ (P C ij : ℝ) / n ≤ eta s J := by
  filter_upwards [NearCalibration.period_estimates s S col] with J hJ n hn ij hij
  obtain ⟨i, j, hnear, _, rfl⟩ := (mem_T s).mp hij
  obtain ⟨hle, hfrac⟩ := hJ n hn i j hnear
  refine ⟨hle.trans ?_, hfrac⟩
  calc s.Q i = place (s.config S col).B (i+1) := (s.place_succ i).symm
       _ ≤ lo C (i+1) (j+1) n := le_max_left ..

/-- An explicit uniform bound for the entire endpoint error in epoch `J`. -/
def edgeBudget (J : ℕ) : ℝ := 4098 * (2 * Real.sqrt (eta s J))

theorem edgeBudget_tendsto : Tendsto (edgeBudget s) atTop (𝓝 0) := by
  change Tendsto (fun J : ℕ ↦ (4098 : ℝ) * (2 * Real.sqrt (eta s J))) atTop (𝓝 0)
  simpa only [Real.sqrt_zero, mul_zero] using (tendsto_const_nhds (x := (4098 : ℝ))).mul
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (eta_tendsto s).sqrt)

theorem eventually_edgeCost_le : ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S col).cell (J+1),
    edgeCost C (T s n) n (P C) ≤ edgeBudget s J := by
  filter_upwards [eventually_hPeriod s S col] with J hJ n hn
  have h := edgeCost_le C (T s n) n (P C) (r := eta s J)
    (fun ij hij ↦ hJ n hn ij (mem_filter.mp hij).1)
  have hcard : ((T s n).card : ℝ) ≤ 4098 := by exact_mod_cast card_T_le s n
  exact h.trans (mul_le_mul_of_nonneg_right hcard (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))

/-- The two numerical inputs packaged for a fixed physical list throughout the stage. -/
theorem eventually_stage (prime : ℕ → ℕ) (cut : ℕ) (hp : ∀ j, 0 < prime j)
    (hslot : ∀ j, prime j ^ 2 ≤ s.augB j) :
    ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S col).cell (J+1),
      Calibrated C (TStage s J) n (weight C Arch.arc prime cut) (D C prime) (3 * eta s J) ∧
      edgeCost C (TStage s J) n (P C) ≤ edgeBudget s J := by
  filter_upwards [eventually_hCal s S col prime cut hp hslot, eventually_edgeCost_le s S col]
    with J hJ he n hn
  rw [← T_eq_TStage_of_mem_cell s S col hn]
  exact ⟨hJ n hn, he n hn⟩

/-- Uniform convergence to zero across the entire target cell. -/
theorem eventually_edgeCost_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S col).cell (J+1), edgeCost C (T s n) n (P C) < ε := by
  filter_upwards [eventually_edgeCost_le s S col, (edgeBudget_tendsto s).eventually_lt_const hε]
    with J hJ hsmall n hn
  exact (hJ n hn).trans_lt hsmall

/-- Change a uniform assertion on chain epochs to an eventual assertion on targets.
The physical cell of a sufficiently large target is `s.epoch n + 1`, not `s.epoch n`. -/
theorem eventually_target {q : ℕ → ℕ → Prop}
    (h : ∀ᶠ J : ℕ in atTop, ∀ n ∈ (s.config S col).cell (J+1), q J n) :
    ∀ᶠ n : ℕ in atTop, q (s.epoch n) n := by
  filter_upwards [s.epoch_tendsto.eventually h, eventually_ge_atTop (s.Q 0)] with n hn hl
  apply hn n
  exact (s.mem_cell S col).mpr ⟨Nat.zero_lt_one.trans ((s.posQ 0).trans_le hl),
    by simp [Chain.stage, hl]⟩

theorem eventually_hCal_target (prime : ℕ → ℕ) (cut : ℕ) (hp : ∀ j, 0 < prime j)
    (hslot : ∀ j, prime j ^ 2 ≤ s.augB j) :
    ∀ᶠ n : ℕ in atTop, Calibrated C (T s n) n (weight C Arch.arc prime cut) (D C prime)
      (3 * eta s (s.epoch n)) :=
  eventually_target s S col (eventually_hCal s S col prime cut hp hslot)

theorem eventually_edgeCost_le_target : ∀ᶠ n : ℕ in atTop,
    edgeCost C (T s n) n (P C) ≤ edgeBudget s (s.epoch n) :=
  eventually_target s S col (eventually_edgeCost_le s S col)

theorem edgeCost_tendsto : Tendsto (fun n ↦ edgeCost C (T s n) n (P C)) atTop (𝓝 0) := by
  apply squeeze_zero' _ (eventually_edgeCost_le_target s S col)
    ((edgeBudget_tendsto s).comp s.epoch_tendsto)
  exact Eventually.of_forall fun n ↦ sum_nonneg fun ij _ ↦
    mul_nonneg (Nat.cast_nonneg _) (kernel_nonneg n _)

end
end Erdos66.Stream.ScheduledHalf
