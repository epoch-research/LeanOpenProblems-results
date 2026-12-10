import Submission.ActivityFrozen
import Submission.ActivityTile
import Submission.FundedChart

/-! # Sparse Bernoulli probabilities on the chosen dyadic chart

Deleting the newest `C` slots saves at least half of their current block mass per
slot.  The square-root logarithmic overhead of the model fits inside any fixed
positive fraction of that reserve. In particular a common sparse cap holds on
both rows of a near pair, including when their stages are in different blocks.
-/

namespace Erdos66.Roll.Activity
open Real Filter
open scoped Topology

variable {g st b : ℕ → ℕ} {A K : ℝ} {c : Chart} {C : ℕ}

/-- Mass in the current block tends to infinity along the slot enumeration. -/
theorem blockMass_grows (hA : 0 < A) (hb : Tendsto b atTop atTop) :
    Tendsto (fun i => Mass.w A (b i)) atTop atTop :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop hA).comp hb

/-- At an adjacent slot the underlying block can grow by at most one. -/
theorem block_pred_close (s : Mass.Schedule g st b) (i : ℕ) : b i ≤ b (i-1)+1 := by
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_sub_one]
    by_contra! h
    have hst : StrictMono st := strictMono_nat_of_lt_succ fun t =>
      s.st_succ t ▸ Nat.lt_add_of_pos_right (s.g_pos t)
    have := hst h
    have := (BlockBudget.in_block s j).2
    have := (BlockBudget.in_block s (j+1)).1
    omega

/-- One-stage offset costs at most a factor two of block mass. -/
theorem blockMass_pred (s : Mass.Schedule g st b) (hA : 0 ≤ A) (i : ℕ) :
    Mass.w A (b i) ≤ 2 * Mass.w A (b (i-1)) := by
  rw [← Mass.w_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (block_pred_close s i)) hA

private theorem level_le_mul (s : Mass.Schedule g st b) (hA : 0 < A) (t : ℕ) :
    (g t : ℝ) ≤ (((g 0 : ℝ)+1)/A) * Mass.w A t := by
  have hlin (t : ℕ) : g t ≤ g 0 + t := by
    induction t with
    | zero => simp
    | succ t ih => exact (s.g_step t).trans (Nat.succ_le_succ ih)
  have hl : (g t : ℝ) ≤ g 0 + (t:ℝ) := by exact_mod_cast hlin t
  have ht : (t : ℝ) ≤ (2:ℝ)^t := by exact_mod_cast (Nat.lt_two_pow_self (n:=t)).le
  have hpow : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  calc (g t : ℝ) ≤ g 0 + (t:ℝ) := hl
       _ ≤ ((g 0 : ℝ)+1) * 2^t := by
         nlinarith only [ht, mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α:=ℝ) (g 0))]
       _ = _ := by unfold Mass.w; field_simp

/-- For a logarithmic slot mass schedule the square-root overhead is only linear in
`w`, absorbed by the exponential reserve. No further rate assumption on `g` is needed. -/
private theorem block_overhead (s : Mass.Schedule g st b)
    (h : Mass.Bounds b A K (fun j => Real.log (c.slot j).r)) (hb : Tendsto b atTop atTop) :
    ∀ᶠ i in atTop, 2 * √(log (c.place (i+1))) ≤ exp (Mass.w A (b i) / 16) := by
  let M := 2*K*(((g 0 : ℝ)+1)/A)
  have hM : 0 ≤ M := by dsimp [M]; have := h.K_nonneg; have := h.A_pos; positivity
  have wpos (i) := Mass.w_pos h.A_pos (b i)
  have hlog (i : ℕ) : log (c.place (i+1)) ≤ M*(Mass.w A (b i))^2 := by
    rw [show log (c.place (i+1)) = Mass.L (fun j => log (c.slot j).r) (i+1) from
      Mass.log_natProd_eq_L (fun j _ => (c.slot j).pos)]
    calc _ ≤ 2*K*(g (b i) : ℝ)*Mass.w A (b i) :=
           Mass.L_le_two_blocks s h (BlockBudget.in_block s i).2
         _ ≤ 2*K*((((g 0:ℝ)+1)/A)*Mass.w A (b i))*Mass.w A (b i) := by
           apply mul_le_mul_of_nonneg_right _ (wpos i).le
           exact mul_le_mul_of_nonneg_left (level_le_mul s h.A_pos _) (by have := h.K_nonneg; positivity)
         _ = _ := by unfold M; ring
  have hsqrt (i : ℕ) : √(log (c.place (i+1))) ≤ √M*Mass.w A (b i) := by
    apply Real.sqrt_le_iff.mpr ⟨mul_nonneg (sqrt_nonneg _) (wpos i).le, ?_⟩
    rw [mul_pow, sq_sqrt hM]
    exact hlog i
  filter_upwards [(blockMass_grows h.A_pos hb).eventually_ge_atTop (1024*√M)] with i hi
  have ht := Real.pow_div_factorial_le_exp (Mass.w A (b i)/16) (div_nonneg (wpos i).le (by norm_num)) 2
  norm_num at ht
  have hx := mul_le_mul_of_nonneg_right hi (wpos i).le
  calc 2 * √(log (c.place (i+1))) ≤ 2*(√M*Mass.w A (b i)) := by gcongr; exact hsqrt i
       _ ≤ (Mass.w A (b i) / 16)^2 / 2 := by nlinarith only [hx]
       _ ≤ _ := ht

/-- A vanishing density and positive exponential reserve hold on the actual Bernoulli
keys when the most recent `C>0` slots are left free. All hypotheses describe the
schedule/tiles; no bounds on the activation probabilities themselves are assumed. -/
theorem stageReserve_of_schedule (s : Mass.Schedule g st b)
    (h : Mass.Bounds b A K (fun j => Real.log (c.slot j).r)) (hb : Tendsto b atTop atTop)
    (hg : Tendsto g atTop atTop) (hC : 0 < C) (hhi : ∀ i, c.hi i = i-C)
    (hl : ∀ᶠ i in atTop, ∀ j ∈ c.active i, (c.slot j).r ≤ (live (c.slot j)).card^2) :
    StageReserve c (fun i => (C:ℝ)*Mass.w A (b i)/2) 1 := by
  have hC' : 0 < (C:ℝ) := by exact_mod_cast hC
  have hgrows := blockMass_grows h.A_pos hb
  refine ⟨(hgrows.const_mul_atTop hC').atTop_div_const (by norm_num), ?_, hl, ?_⟩
  · have hgb : Tendsto (fun i => g (b i-1)) atTop atTop := hg.comp ((tendsto_sub_atTop_nat 1).comp hb)
    filter_upwards [hgb.eventually_ge_atTop C, eventually_ge_atTop C] with i hgi hii
    have hc (t : ℕ) : log (c.place t) = Mass.L (fun j => log (c.slot j).r) t :=
      Mass.log_natProd_eq_L (fun j _ => (c.slot j).pos)
    have hrec := (Mass.L_recent_bounds s h hgi (BlockBudget.in_block s i).1
      (BlockBudget.in_block s i).2 hii).1
    have hpos (t) : 0 < (c.place t : ℝ) := by exact_mod_cast c.place_pos t
    rw [period, hhi, ← log_le_log_iff (hpos _) (mul_pos (hpos _) (exp_pos _)), log_mul (hpos _).ne' (exp_pos _).ne',
      log_exp, hc, hc]
    linarith only [hrec]
  · filter_upwards [block_overhead s h hb] with i hi
    simp only [mul_one]
    apply hi.trans (exp_le_exp.mpr ?_)
    have h' : (1:ℝ) ≤ C := by exact_mod_cast hC
    have hw := Mass.w_pos h.A_pos (b i)
    have := mul_le_mul_of_nonneg_right h' hw.le
    linarith

/-- An infinite-stage common near cap with the current (not previous) dyadic mass. -/
theorem near_cap_of_schedule (s : Mass.Schedule g st b) (hA : 0 < A)
    (h : StageReserve c (fun i => (C:ℝ)*Mass.w A (b i)/2) 1) :
    ∀ᶠ i in atTop, ∀ k : Key, k.i = i-1 ∨ k.i = i →
      prob c Kernel.model k ≤ exp (-(C:ℝ)*Mass.w A (b i)/16) := by
  filter_upwards [eventually_near_prob_of_stage (h.eventually_model_stage le_rfl)] with i hh k hk
  apply (hh k hk).trans (exp_le_exp.mpr ?_)
  have hp := mul_le_mul_of_nonneg_left (blockMass_pred s hA.le i) (Nat.cast_nonneg (α:=ℝ) C)
  have hq := mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (Mass.w_pos hA (b i)).le
  have hmin : (C:ℝ)*Mass.w A (b i)/4 ≤ nearReserve (fun i => (C:ℝ)*Mass.w A (b i)/2) i :=
    le_min (by linarith only [hp]) (by linarith only [hq])
  linarith only [hmin]

end Erdos66.Roll.Activity

namespace Erdos66.Roll.Funding.Chosen
open Activity Real Filter

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor C : ℕ}
variable (a : Chosen D guard err extra floor)

/-- All stages of the funded chart meet the local square-root population test,
including initial stages before the other reserve estimates start to hold. -/
lemma activity_live_all (C j : ℕ) : ((a.chart C).slot j).r ≤ (live ((a.chart C).slot j)).card^2 :=
  radix_le_live_sq _ (a.supplied j).good

/-- The exact funded chart itself discharges every assumption of `StageReserve`. -/
theorem activity_reserve (hC : 0 < C) : StageReserve (a.chart C) (fun i => (C:ℝ)*a.w i/2) 1 :=
  stageReserve_of_schedule a.cal.schedule (a.mass_bounds C) a.cal.tendsto_block a.cal.grow hC (fun _ => rfl)
    (.of_forall fun _ j _ => a.activity_live_all C j)

/-- Exact unclamping at the frozen profile in the actual chosen chart. -/
theorem eventually_activity_unclipped (hC : 0 < C) : ∀ᶠ n in atTop,
    Frozen.Unclipped (a.chart C) (density (a.chart C)) (prob (a.chart C) Kernel.model) n :=
  (a.activity_reserve hC).eventually_model_unclipped le_rfl

/-- Exponential activity bound shared by the two near stages on the chosen chart. -/
theorem eventually_activity_near_cap (hC : 0 < C) : ∀ᶠ i in atTop, ∀ k : Key, k.i = i-1 ∨ k.i = i →
    prob (a.chart C) Kernel.model k ≤ exp (-(C:ℝ)*a.w i/16) :=
  near_cap_of_schedule a.cal.schedule a.cal.pos (a.activity_reserve hC)

end Erdos66.Roll.Funding.Chosen
