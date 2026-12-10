import Submission.ScheduleUse
import Submission.StreamCore

/-! # Using the sliding schedule as a physical stream configuration -/

namespace Erdos66.Sliding.Chain
open Erdos66.Stream Finset Filter Topology
noncomputable section
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- Physical slot and epoch `i+1` correspond to chain slot and epoch `i`.
Slot zero is never active, and its finite initial cell may be discarded. -/
def config (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ) : Configuration where
  B := s.augB
  S := fun | 0 => ∅ | i+1 => S i
  color := fun | 0 => fun _ => 0 | i+1 => c i
  lo := fun | 0 => 0 | i+1 => s.lo i + 1
  hi := fun | 0 => 0 | i+1 => s.hi i + 1

@[simp] theorem place_succ (i : ℕ) : place s.augB (i+1) = s.Q i := s.prod_aug i

variable (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ)

@[simp] theorem config_cell_succ (i : ℕ) :
    (s.config S c).cell (i+1) = Ico (s.Q i) (s.Q (i+1)) := by
  simp only [Configuration.cell,config,place_succ]

@[simp] theorem config_cell_zero : (s.config S c).cell 0 = Ico 1 (s.Q 0) := by
  change Ico (place s.augB 0) (place s.augB (0+1)) = _
  rw [place_succ]; simp [place]

/-- Physical epoch of a natural number (value zero for the finite initial segment). -/
def stage (n : ℕ) : ℕ := if s.Q 0 ≤ n then s.epoch n + 1 else 0

theorem stage_tendsto : Tendsto s.stage atTop atTop := by
  apply tendsto_atTop_mono' atTop _ s.epoch_tendsto
  filter_upwards [eventually_ge_atTop (s.Q 0)] with n h
  simp [stage,h]

theorem epoch_eq_of_bounds {n i : ℕ} (hl : s.Q i ≤ n) (hu : n < s.Q (i+1)) : s.epoch n = i := by
  have hn : s.Q 0 ≤ n := (s.Qmono.monotone (Nat.zero_le _)).trans hl
  have := s.epoch_bounds hn
  apply le_antisymm
  · by_contra! h; linarith only [hu, this.1, s.Qmono.monotone (Nat.succ_le_of_lt h)]
  · by_contra! h; linarith only [hl, this.2, s.Qmono.monotone (Nat.succ_le_of_lt h)]

theorem mem_cell {n i : ℕ} : n ∈ (s.config S c).cell i ↔ 0 < n ∧ s.stage n = i := by
  cases i with
  | zero =>
    rw [config_cell_zero,mem_Ico]
    unfold stage; by_cases h : s.Q 0 ≤ n <;> simp [h]; omega
  | succ i =>
    rw [config_cell_succ,mem_Ico]
    constructor
    · rintro ⟨hl,hu⟩
      have hn : s.Q 0 ≤ n := (s.Qmono.monotone (Nat.zero_le _)).trans hl
      refine ⟨(lt_trans Nat.zero_lt_one (s.posQ _)).trans_le hl,?_⟩
      simp [stage,hn,s.epoch_eq_of_bounds hl hu]
    · rintro ⟨_,h⟩
      unfold stage at h
      split_ifs at h with hlow
      · replace h : s.epoch n = i := by omega
        simpa [←h] using s.epoch_bounds hlow

theorem near_outside_size : ∀ᶠ j : ℕ in atTop, ∀ i, s.hi j ≤ i → i ≤ j →
    s.L (j+1) - s.L (s.hi i) + s.L (s.lo j) ≤ 263000 * s.X j ∧ s.lo j ≤ s.hi i := by
  filter_upwards [s.prefix_bounds,s.rank_tendsto.eventually_ge_atTop 262500] with j hp hr i hi hij
  have hpos := s.Xpos j
  have hle : s.hi i ≤ j := (Nat.sub_le i 2048).trans hij
  have hs := s.span_upper hle
  have hdiff : j - s.hi i ≤ 4096 := by change j-2048 ≤ i at hi; change j-(i-2048) ≤ _; omega
  have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff : ((j-s.hi i : ℕ):ℝ) ≤ 4096) (by positivity : 0 ≤ 64*s.X j)
  have hs' := hs.trans hu
  norm_num only [Nat.cast_ofNat] at hs'
  have hlog : Real.log (s.B j) ≤ 64*s.X j := (s.bound j).2
  refine ⟨by rw [s.Lstep]; linarith only [hs', hlog, hp.2.1, hpos],?_⟩
  have hr' : (262500:ℝ) ≤ s.r j := by exact_mod_cast hr
  have hx : s.X j * s.r j = s.L j := div_mul_cancel₀ _ (s.rpos j).ne'
  apply s.Lmono.le_iff_le.mp
  linarith only [hs', hp.2.1, hx, mul_nonneg hpos.le (sub_nonneg.mpr hr'), hpos]

/-- For all near old/new epoch pairs, their logarithmic locations agree to relative `o(1)`,
uniformly all the way down to the initial point of the smaller cell. -/
theorem near_log_lower {ε : ℝ} (he : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ i, s.hi j ≤ i → i ≤ j →
    ∀ n : ℕ, n ≤ 2*s.Q (j+1) → (1-ε)*Real.log n ≤ s.L i := by
  obtain ⟨R,hR⟩ := exists_nat_gt (132000/ε)
  filter_upwards [s.rank_tendsto.eventually_ge_atTop R,s.suffix_bounds, s.X_tendsto.eventually_ge_atTop 1] with j hr hsh hX i hi _ n hn
  by_cases hz : n=0
  · simp [hz, (s.Lpos _).le]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz) : 0 < (n:ℝ))
    (Nat.cast_le.mpr hn : (n:ℝ) ≤ ((2*s.Q (j+1):ℕ):ℝ))
  push_cast at hlog
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (lt_trans Nat.zero_lt_one (s.posQ _)).ne')] at hlog
  have hr' : (R:ℝ) ≤ s.r j := Nat.cast_le.mpr hr
  have hp := s.Xpos j
  have hstep := s.Lstep j
  have hlog' : Real.log n ≤ s.L j + 66*s.X j := by
    change Real.log n ≤ Real.log 2 + s.L (j+1) at hlog
    have hbnd : Real.log (s.B j) ≤ 64 * s.X j := (s.bound j).2
    linarith only [hlog, hstep, hbnd, hX, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hinc := s.Lmono.monotone hi
  by_cases hcmp : Real.log n ≤ s.L i
  · linarith only [hcmp, mul_nonneg he.le (Real.log_natCast_nonneg n)]
  have hdef := hsh.2.1
  have heR := (div_lt_iff₀ he).mp hR
  have hpR := mul_nonneg (sub_nonneg.mpr hr') he.le
  have hpX := mul_nonneg hp.le (sub_nonneg.mpr (show 132000 ≤ (s.r j:ℝ)*ε by linarith only [heR,hpR]))
  have hx : s.X j * s.r j = s.L j := div_mul_cancel₀ _ (s.rpos j).ne'
  by_cases he1 : ε ≤ 1
  · linarith only [mul_nonneg (sub_nonneg.mpr hlog') (sub_nonneg.mpr he1),hpX,
       mul_nonneg he.le hp.le, congrArg (· * ε) hx, hdef, hinc, hp]
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_natCast_nonneg n)).trans (s.Lpos _).le

/-- Every old epoch where the new physical free prefix does not already pin the old
summand uniquely has sufficiently large logarithmic selector slack. -/
theorem far_slack : ∀ᶠ j : ℕ in atTop, ∀ i, s.lo j ≤ i → i ≤ j →
    192*s.X j / s.r j ≤ s.X i ∧ s.r j ≤ s.r i + 1 := by
  filter_upwards [s.prefix_bounds] with j hp i hi hij
  have h := hp.1.trans (s.Lmono.monotone hi)
  refine ⟨?_,s.slowly (show s.X j ≤ s.L i by linarith only [h,s.Xpos j])⟩
  apply div_le_div₀ (s.Lpos _).le h (s.rpos i)
  exact Nat.cast_le.mpr (s.rank_mono hij)

end
end Erdos66.Sliding.Chain
