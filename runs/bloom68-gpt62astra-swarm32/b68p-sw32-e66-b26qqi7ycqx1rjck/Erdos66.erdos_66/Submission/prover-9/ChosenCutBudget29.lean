import Submission.FundedChart
import Submission.CoarseBudget
import Submission.ChartNearGate

/-! # Coarse cuts on a funded chart

All counts below concern whole physical keys. For upper bounds on the suffix and
on the high-cut mismatch, a slot before `k+1` costs at most `22 * w k` even if it
is in an earlier block. The passive prefix is different: its bound comes from
the dyadic saving at the start of the lagged block.
-/

namespace Erdos66.Roll.Funding.Chosen

open Finset Filter Real

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Chosen D guard err extra floor)

private lemma width_mono29 : Monotone a.w := fun _ _ hij =>
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (BlockBudget.block_mono a.cal.schedule hij)) a.cal.pos.le

private lemma width_top29 : Tendsto a.w atTop atTop :=
  Tendsto.const_mul_atTop a.cal.pos ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp a.cal.tendsto_block)

private lemma lag_factor29 {r : ℕ} (h : 8 ≤ r) : 22 * ((r : ℝ) / 2^r) ≤ 1 := by
  rw [← mul_div_assoc, div_le_one (by positivity)]
  induction r, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h₈ : (8 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_add_one, pow_succ]
    linarith

private lemma low_log29 (C i : ℕ) (hi : 8 ≤ a.level i) :
    log ((a.chart C).place ((a.chart C).lo i)) ≤ a.w i := by
  rw [a.log_place]
  have hcut : (a.chart C).lo i ≤ a.cal.st (a.cal.b i - a.level i) := min_le_left ..
  calc
    _ ≤ _ := Mass.L_mono (a.mass_bounds C) hcut
    _ ≤ 22 * ((a.level i : ℝ) / 2^(a.level i)) * a.w i :=
      Mass.L_lag_le a.cal.schedule (a.mass_bounds C) (a.cal.b i)
    _ ≤ _ := mul_le_of_le_one_left (a.w_pos i).le (lag_factor29 hi)

private lemma span_log29 (C : ℕ) {u v k : ℕ} (huv : u ≤ v) (hvk : v ≤ k+1) :
    log ((a.chart C).place v) - log ((a.chart C).place u) ≤ ((v-u : ℕ) : ℝ) * (22*a.w k) := by
  rw [a.log_place, a.log_place]
  apply (Mass.L_sub_bounds (lo := 0) huv ?_).2
  intro j _ hj
  exact ⟨(a.mass_bounds C).mass_nonneg j, ((a.mass_bounds C).upper j).trans
    (mul_le_mul_of_nonneg_left (a.width_mono29 (by omega : j ≤ k)) (by norm_num))⟩

private lemma side_bounds29 {i k : ℕ} (hi : i ∈ Chart.sides k) : i ≤ k ∧ k ≤ i+1 := by
  simp only [Chart.sides, mem_insert, mem_singleton] at hi
  omega

private lemma high_eq29 (C k : ℕ) : (a.chart C).coarseHigh29 k = k-C :=
  max_eq_right (Nat.sub_le_sub_right (Nat.sub_le k 1) C)

private lemma suffix_log29 (C k : ℕ) :
    log ((a.chart C).supN k) - log ((a.chart C).place ((a.chart C).coarseHigh29 k)) ≤
      (22*((C : ℝ)+2))*a.w k := by
  rw [a.high_eq29]
  have hlen : (((k+1-(k-C) : ℕ) : ℝ)) ≤ (C:ℝ)+2 := by
    exact_mod_cast (show k+1-(k-C) ≤ C+2 by omega)
  calc
    _ ≤ _ := a.span_log29 C (show k-C ≤ k+1 by omega) le_rfl
    _ ≤ ((C:ℝ)+2) * (22*a.w k) := mul_le_mul_of_nonneg_right hlen (by positivity [a.w_pos k])
    _ = _ := by ring

private lemma mismatch_log29 (C : ℕ) {k i : ℕ} (hs : i ∈ Chart.sides k) :
    log ((a.chart C).place ((a.chart C).coarseHigh29 k)) - log ((a.chart C).place ((a.chart C).hi i)) ≤
      22*a.w k := by
  rw [a.high_eq29]
  have hi := side_bounds29 hs
  have hlen : (((k-C-(i-C) : ℕ) : ℝ)) ≤ 1 := by exact_mod_cast (show k-C-(i-C) ≤ 1 by omega)
  exact (a.span_log29 C (show i-C ≤ k-C by omega) (show k-C ≤ k+1 by omega)).trans
    (mul_le_of_le_one_left (by positivity [a.w_pos k]) hlen)

private lemma labels_log29 (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r) (C : ℕ) {k i : ℕ}
    (hs : i ∈ Chart.sides k) : log ((a.chart C).labelCost (fun j => (a.tile j).keyPalette) i) ≤ a.w k := by
  have hi := side_bounds29 hs
  have h := (a.near_costs hD hd C hi.1 hi.2 ((a.chart C).active i) (Subset.rfl)).1
  exact ((a.chart C).log_labelCost_keyPalette_le_raw a.tile i).trans (h.trans (half_le_self (a.w_pos k).le))

/-- The five deterministic cut charges for the actual chart and its whole-label palette.
There is no floor or reserve restriction for these upper bounds. -/
theorem cut_budget (C : ℕ) (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r) :
    ∀ᶠ k : ℕ in atTop, (a.chart C).CutBudget (fun j => (a.tile j).keyPalette) k
      (a.w k) (22*((C:ℝ)+2)) 22 := by
  filter_upwards [a.width_top29.eventually_ge_atTop 1,
    (a.level_tendsto.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop 8] with k hw hprev
  refine ⟨hw, ?_, a.suffix_log29 C k, fun i hs => a.mismatch_log29 C hs,
    fun i hs => a.labels_log29 hD hd C hs⟩
  intro i hs
  obtain ⟨hik,hki⟩ := side_bounds29 hs
  exact (a.low_log29 C i (hprev.trans (a.level_mono (by omega : k-1 ≤ i)))).trans (a.width_mono29 hik)

/-- The actual uniform degree majorant and the context-by-vertex union factor. -/
theorem coarse_counts29 (C : ℕ) (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r) :
    let c := a.chart C
    ∀ᶠ k : ℕ in atTop,
      ((4 * NearGate.cost c k (fun j => (a.tile j).keyPalette) : ℕ) : ℝ) ≤ exp (27*a.w k) ∧
      (Fintype.card (NearGate.Ctx c k) : ℝ) * (NearRows.V c k).card ≤
        exp ((44*((C:ℝ)+2)+29)*a.w k) := by
  filter_upwards [a.cut_budget C hD hd] with k hk
  obtain ⟨_, d, v⟩ := hk.exp_bounds (a.chart C) ((a.chart C).covers_keyPalette a.tile (fun _ => rfl))
  constructor
  · norm_num at d; exact d
  · rw [NearGate.V_eq_keysIn]
    rw [show 2*(22*((C:ℝ)+2))+22+7 = 44*((C:ℝ)+2)+29 by ring] at v
    exact v

/-- Rounded numerical constants for the production reserve `C = 4096`. -/
theorem coarse_counts4096_29 (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r) :
    let c := a.chart 4096
    ∀ᶠ k : ℕ in atTop,
      ((4 * NearGate.cost c k (fun j => (a.tile j).keyPalette) : ℕ) : ℝ) ≤ exp (27*a.w k) ∧
      (Fintype.card (NearGate.Ctx c k) : ℝ) * (NearRows.V c k).card ≤ exp (200000*a.w k) := by
  filter_upwards [a.coarse_counts29 4096 hD hd] with k hk
  exact ⟨hk.1, hk.2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (a.w_pos k).le))⟩

/-- Deterministic gap when the marginal bound is at most `exp (-256 * w)`.
This uses an explicit hypothesis on `p`; it asserts no probabilistic estimate. -/
theorem coarse_degree_pmax29 (C : ℕ) (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r)
    {p : ℕ → ℝ} (hp : ∀ᶠ k in atTop, 0 ≤ p k ∧ p k ≤ exp (-256*a.w k)) :
    let d := fun k => ((4 * NearGate.cost (a.chart C) k (fun j => (a.tile j).keyPalette) : ℕ) : ℝ)
    ∀ᶠ k in atTop, 0 ≤ d k * p k ∧ d k * p k ≤ exp (-229*a.w k) := by
  filter_upwards [a.coarse_counts29 C hD hd, hp] with k hk hpₖ
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hpₖ.1, ?_⟩
  calc _ ≤ exp (27*a.w k)*exp (-256*a.w k) := mul_le_mul hk.1 hpₖ.2 hpₖ.1 (exp_pos _).le
       _ = _ := by rw [← exp_add]; congr 1; ring

end Erdos66.Roll.Funding.Chosen
