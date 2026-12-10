import Submission.RollTiny21
import Submission.RollCount18
import Submission.RollRate25
import Submission.Control

/-!
# Uniform summable control of very remote pairs

The estimates hold in every finite mask table at once (with no relation
between the masks at different horizons). The only scale condition depends
on the desired width-dependent tolerance. We give both the per-input estimate
and the simultaneous estimate over an entire epoch, which sums independently
of the upper endpoint of that epoch.
-/
noncomputable section
namespace Erdos66.Roll
open Finset Filter

namespace Tiny21

/-- One admissible slowness requirement. The internal tolerance is a quarter
of the requested one to replace `2 * log(n+1)` by `4 * log n`. -/
def stageGood (ε : ℕ → ℝ) : Test := fun d _ x => Real.exp (8 / (ε d / 4)) ≤ Real.sqrt x

theorem stageGood_admissible (ε : ℕ → ℝ) : (stageGood ε).admissible := by
  apply Eventually.of_forall; intro d
  apply Eventually.of_forall; intro j
  filter_upwards [eventually_ge_atTop ((Real.exp (8 / (ε d / 4)))^2)] with x hx
  exact (Real.le_sqrt' (Real.exp_pos _)).mpr hx

/-- A telescoping raw probability budget on a finite interval. -/
private lemma exp_bound {n : ℕ} (hn : 0 < n) :
    2*Real.exp (-7*Real.log (n+1:ℝ)) ≤ 2/(n:ℝ) - 2/(n+1:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : Real.exp (-7*Real.log (n+1:ℝ)) = (((n:ℝ)+1)^7)⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← Real.exp_log (show 0 < ((n:ℝ)+1)^7 by positivity), Real.log_pow]
    norm_num
  have hp : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^7 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ = 2 / (((n:ℝ)+1)^7) := by rw [he, div_eq_mul_inv]
    _ ≤ 2 / (((n:ℝ)+1)^2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hp
    _ ≤ _ := by field_simp; nlinarith

lemma sum_raw_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, 2*Real.exp (-7*Real.log (n+1:ℝ)) ≤ 2/(a:ℝ) := by
  let f := fun n : ℕ => -(2/(n:ℝ))
  calc
    _ ≤ ∑ n ∈ Ico a b, (f (n+1) - f n) := by
      apply sum_le_sum; intro n hn
      simpa [f, sub_eq_add_neg, add_comm] using exp_bound (ha.trans_le (mem_Ico.mp hn).1)
    _ = _ := sum_Ico_sub f hab
    _ ≤ _ := by dsimp [f]; linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg (α:=ℝ) b)]

/-- Explicit summable cost, independent even of the particular rolling model. -/
def budget (v : ℕ) : ℝ := 2 * (1/2:ℝ)^v

lemma summable_budget : Summable budget :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _

end Tiny21

variable (M : Model)

private lemma table_valid (B : ℕ) : Bern.Valid (fun i : M.keyUniverse B => M.rate i.1) := by
  intro i
  refine ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) ?_), min_le_left ..⟩
  exact mul_nonneg (ArchWeights.a_pos _).le (Real.sqrt_nonneg _)

/-- Fix the large model's canonical rate and finite mask extension. -/
theorem Model.tinyTable_tail (hl : Monotone M.left) {n t : ℕ}
    (hn1 : M.N (t+1) ≤ n) (hn2 : n < M.N (t+2))
    (B : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hx : Real.exp (8 / ε) ≤ Real.sqrt (Real.log (n+1:ℝ))) :
    Bern.prob (fun i : M.keyUniverse B => M.rate i.1)
      (fun bits => 2*ε*Real.log (n+1:ℝ) ≤ ((M.tinyActual n (M.liftMask B bits)).card:ℝ)) ≤
      2*Real.exp (-7*Real.log (n+1:ℝ)) := by
  refine M.tinyActual_tail hl hn1 hn2 _ _ (table_valid M B) (fun _ => min_le_right ..) _ ?_ hε hx
  intro bits s hs i hi hon
  by_cases h : i ∈ M.keyUniverse B
  · exact ⟨h, by simpa [Model.liftMask,h] using hon⟩
  · simp [Model.liftMask,h] at hon

/-- The canonical graph failure event, with exactly `log n` normalization. -/
def Model.tinyFailure (B n : ℕ) (δ : ℝ) (bits : M.keyUniverse B → Bool) : Prop :=
  δ * Real.log n ≤ ((M.tinyActual n (M.liftMask B bits)).card:ℝ)

/-- Pointwise budget at the actual epoch `v` (rather than the precurrent index
`t` with `v=t+1`). The horizons and the locations are both uniform. -/
theorem Model.eventually_tinyFailure (hl : Monotone M.left) {d j : ℕ → ℕ} (ε : ℕ → ℝ)
    (hε : ∀ᶠ v in atTop, 0 < ε (d v)) (hm : M.meets d j (Tiny21.stageGood ε)) :
    ∀ᶠ v : ℕ in atTop, ∀ B n : ℕ, M.N v ≤ n → n < M.N (v+1) →
      Bern.prob (fun i : M.keyUniverse B => M.rate i.1) (M.tinyFailure B n (ε (d v))) ≤
        2*Real.exp (-7*Real.log (n+1:ℝ)) := by
  filter_upwards [hm,hε,eventually_ge_atTop (2:ℕ)] with v hv hεv h2v
  intro B n hn hn'
  have hn2 : 2 ≤ n := h2v.trans ((M.le_N v).trans hn)
  have hlog : Real.log (n+1:ℝ) ≤ 2*Real.log n := by
    have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
    calc
      _ ≤ Real.log ((n:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hL : Real.log (M.U (v-6*d v-10)) ≤ Real.log (n+1:ℝ) := by
    apply Real.log_le_log (by exact_mod_cast M.U_pos (v-6*d v-10))
    have hUn := (M.U_mono (show v-6*d v-10 ≤ v by omega)).trans ((M.U_le_N v).trans hn)
    linarith [show (M.U (v-6*d v-10) : ℝ) ≤ n by exact_mod_cast hUn]
  have hsize := hv (d v) (mem_Icc.mpr (by omega)) (j v) (mem_Icc.mpr (by omega)) _ hL
  have ht : v-1+1=v := by omega
  have ht' : v-1+2=v+1 := by omega
  apply le_trans (Bern.prob_mono (table_valid M B) (Q := fun bits =>
      2*(ε (d v)/4)*Real.log (n+1:ℝ) ≤ ((M.tinyActual n (M.liftMask B bits)).card:ℝ)) ?_)
    (M.tinyTable_tail hl (t:=v-1) (ht ▸ hn) (ht' ▸ hn') B (by positivity) hsize)
  intro bits h; dsimp [tinyFailure] at h
  have hmul := mul_le_mul_of_nonneg_left hlog hεv.le
  linarith

/-- Failure of the tiny test in the raw graph-packet normalization. -/
theorem Model.eventually_tinyPacket (hl : Monotone M.left) {d j : ℕ → ℕ} (ε : ℕ → ℝ)
    (hε : ∀ᶠ v in atTop, 0 < ε (d v)) (hm : M.meets d j (Tiny21.stageGood ε)) :
    ∀ᶠ v : ℕ in atTop, ∀ B n : ℕ, M.N v ≤ n → n < M.N (v+1) →
      Bern.prob (fun i : M.keyUniverse B => M.rate i.1)
        (fun bits => 2*ε (d v)*Real.log (n+1:ℝ) ≤ ((M.tinyActual n (M.liftMask B bits)).card:ℝ)) ≤
          4*Real.exp (-4*Real.log (M.N v:ℝ)) := by
  filter_upwards [M.eventually_tinyFailure hl ε hε hm,hε] with v hv hεv
  intro B n hn hn'
  have hp : (0:ℝ)<n := by exact_mod_cast (M.N_pos v).trans_le hn
  have hlog := Real.log_le_log hp (by linarith : (n:ℝ) ≤ n+1)
  have hx : Real.log (M.N v:ℝ) ≤ Real.log (n+1:ℝ) :=
    (Real.log_le_log (by exact_mod_cast M.N_pos v) (by exact_mod_cast hn)).trans hlog
  have hl0 := Real.log_natCast_nonneg n
  calc
    _ ≤ _ := Bern.prob_mono (table_valid M B) (Q := M.tinyFailure B n (ε (d v))) (by
      intro bits hz; unfold tinyFailure
      have h1 := mul_le_mul_of_nonneg_left hlog hεv.le
      have h2 := mul_nonneg hεv.le hl0
      exact le_trans (by linarith : ε (d v)*Real.log n ≤ 2*ε (d v)*Real.log (n+1:ℝ)) hz)
    _ ≤ _ := hv B n hn hn'
    _ ≤ _ := mul_le_mul (by norm_num : (2:ℝ) ≤ 4)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by norm_num)

private lemma two_pow_le_U (v : ℕ) : 2^v ≤ M.U v := by
  induction v with
  | zero => exact M.seed_pos
  | succ k ih =>
    rw [pow_succ, M.U_succ]
    exact Nat.mul_le_mul ih (le_trans (by decide : 2 ≤ 4) (M.rad_four_le k))

/-- Very-remote failures can also be charged directly against their own
summable stage sequence (no counting argument for near signatures is used). -/
theorem Model.eventually_tinyStage (hl : Monotone M.left) {d j : ℕ → ℕ} (ε : ℕ → ℝ)
    (hε : ∀ᶠ v in atTop, 0 < ε (d v)) (hm : M.meets d j (Tiny21.stageGood ε)) :
    ∀ᶠ v : ℕ in atTop, ∀ B : ℕ,
      Bern.prob (fun i : M.keyUniverse B => M.rate i.1) (fun bits =>
        ∃ n ∈ Ico (M.N v) (M.N (v+1)), M.tinyFailure B n (ε (d v)) bits) ≤ Tiny21.budget v := by
  filter_upwards [M.eventually_tinyFailure hl ε hε hm] with v hv
  intro B
  let S := Ico (M.N v) (M.N (v+1))
  let p := fun i : M.keyUniverse B => M.rate i.1
  have hhp := table_valid M B
  calc
    _ ≤ Bern.prob p (fun bits => ∃ i:S, M.tinyFailure B i (ε (d v)) bits) := by
      apply Bern.prob_mono hhp; rintro bits ⟨n,hn,h⟩; exact ⟨⟨n,hn⟩,h⟩
    _ ≤ ∑ i:S, Bern.prob p (M.tinyFailure B i (ε (d v))) := Bern.prob_exists_le_sum hhp _
    _ ≤ ∑ i:S, 2*Real.exp (-7*Real.log (i.1+1:ℝ)) :=
      sum_le_sum fun i _ => hv B i (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2
    _ = ∑ n∈S, 2*Real.exp (-7*Real.log (n+1:ℝ)) := sum_coe_sort S (fun n : ℕ => 2*Real.exp (-7*Real.log (n+1:ℝ)))
    _ ≤ 2/(M.N v : ℝ) := Tiny21.sum_raw_le (M.N_pos _) ((M.N_mono hl) (Nat.le_succ v))
    _ ≤ 2/(2:ℝ)^v := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (two_pow_le_U M v).trans (M.U_le_N _)
    _ = _ := by simp [Tiny21.budget, div_eq_mul_inv]

end Erdos66.Roll
