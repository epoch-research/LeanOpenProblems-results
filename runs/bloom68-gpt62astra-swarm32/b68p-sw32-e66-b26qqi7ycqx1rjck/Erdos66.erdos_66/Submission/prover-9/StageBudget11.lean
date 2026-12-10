import FormalConjecturesUtil

/-! # Summability budgets at two entropy scales -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Erdos66.StageBudget

structure Superlog (S : ℕ → ℝ) : Prop where
  pos : ∀ᶠ k in atTop, 0 < S k
  growth : Tendsto (fun k : ℕ ↦ Real.log k / S k) atTop (𝓝 0)

theorem superlog_of_linear {S : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ k : ℕ in atTop, (k : ℝ)*c ≤ S k) : Superlog S := by
  have hpos : ∀ᶠ k in atTop, 0 < S k := by
    filter_upwards [hs, eventually_gt_atTop (0 : ℕ)] with k hk hkp
    exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hkp) hc) hk
  refine ⟨hpos, ?_⟩
  have hNat : Tendsto (fun k : ℕ ↦ Real.log k / (k:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun k : ℕ ↦ (Real.log k / k) / c) atTop (𝓝 0) by simpa using hNat.div_const c)
  · filter_upwards [hpos] with k hk
    exact div_nonneg (Real.log_natCast_nonneg k) hk.le
  · filter_upwards [hs, eventually_gt_atTop (0 : ℕ)] with k hk hkp
    simpa [div_div] using div_le_div_of_nonneg_left (Real.log_natCast_nonneg k)
      (mul_pos (Nat.cast_pos.mpr hkp : (0:ℝ)<k) hc) hk

theorem Superlog.summable_exp {S : ℕ → ℝ} (hS : Superlog S) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k ↦ Real.exp (-δ * S k)) := by
  have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply hp.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hS.pos, hS.growth.eventually_lt_const (show 0 < δ/2 by linarith),
    eventually_gt_atTop (0 : ℕ)] with k hpos hlt hk
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.rpow_def_of_pos (by exact_mod_cast hk : (0 : ℝ) < k)]
  exact Real.exp_le_exp.mpr (by nlinarith [(div_lt_iff₀ hpos).mp hlt])

theorem summable_scaled_cost {S H count prob : ℕ → ℝ} (hS : Superlog S) {a b F : ℝ}
    (hab : a < b) (_hF : 0 ≤ F) (hnn : ∀ᶠ k in atTop, 0 ≤ count k ∧ 0 ≤ prob k)
    (hcnt : ∀ᶠ k in atTop, count k ≤ Real.exp (H k))
    (hH : ∀ᶠ k in atTop, H k ≤ a * S k)
    (hprob : ∀ᶠ k in atTop, prob k ≤ F * Real.exp (-b * S k)) :
    Summable (fun k ↦ count k * prob k) := by
  apply ((hS.summable_exp (sub_pos.mpr hab)).mul_left F).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hnn, hcnt, hH, hprob] with k h0 hc hh hp
  have hc' := hc.trans (Real.exp_le_exp.mpr hh)
  rw [Real.norm_of_nonneg (mul_nonneg h0.1 h0.2)]
  calc
    _ ≤ Real.exp (a * S k) * (F * Real.exp (-b * S k)) :=
      mul_le_mul hc' hp h0.2 (Real.exp_pos _).le
    _ = F * Real.exp (-(b-a) * S k) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

theorem summable_fine {L H count prob : ℕ → ℝ} (hL : Superlog L) {b F : ℝ}
    (hb : 0 < b) (hF : 0 ≤ F) (hnn : ∀ᶠ k in atTop, 0 ≤ count k ∧ 0 ≤ prob k)
    (hcnt : ∀ᶠ k in atTop, count k ≤ Real.exp (H k))
    (hH : Tendsto (fun k ↦ H k / L k) atTop (𝓝 0))
    (hprob : ∀ᶠ k in atTop, prob k ≤ F * Real.exp (-b * L k)) :
    Summable (fun k ↦ count k * prob k) := by
  apply summable_scaled_cost hL (show b/2 < b by linarith) hF hnn hcnt _ hprob
  filter_upwards [hL.pos, hH.eventually_lt_const (show 0 < b/2 by linarith)] with k hk h
  exact ((div_lt_iff₀ hk).mp h).le

theorem coarse_cost_le {w cnt dp C g δ : ℝ} {m : ℕ} (hw : 0 ≤ w)
    (hcnt : cnt ≤ Real.exp (C*w)) (hdp : 0 ≤ dp) (hrate : dp ≤ Real.exp (-g*w))
    (hm : C + δ ≤ (m:ℝ)*g) :
    cnt * dp^m ≤ Real.exp (-δ*w) := by
  calc
    _ ≤ Real.exp (C*w) * (Real.exp (-g*w))^m :=
      mul_le_mul hcnt (pow_le_pow_left₀ hdp hrate _) (pow_nonneg hdp _) (Real.exp_pos _).le
    _ = Real.exp ((C - (m:ℝ)*g)*w) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hw)

theorem exists_fixed_gate (C : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ m : ℕ, 0 < m ∧ ∀ {w cnt dp : ℝ}, 0 ≤ w → cnt ≤ Real.exp (C*w) →
      0 ≤ dp → dp ≤ Real.exp (-g*w) → cnt*dp^m ≤ Real.exp (-w) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((C+1)/g)
  refine ⟨m+1, Nat.succ_pos _, fun hw hc hd hr ↦ ?_⟩
  simpa using coarse_cost_le (δ := 1) (m := m+1) hw hc hd hr (by
    have := (div_lt_iff₀ hg).mp hm
    push_cast
    nlinarith)

theorem ae_good {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (E : ℕ → ℕ → Set Ω) (hc : ℕ → ℝ) (hn hf : ℕ → ℕ → ℝ)
    (sc : Summable hc) (sn : ∀ j, Summable (hn j)) (sf : ∀ j, Summable (hf j))
    (bd : ∀ j, ∀ᶠ k in atTop, μ.real (E j k) ≤ hc k + hn j k + hf j k) :
    ∀ᵐ ω ∂μ, ∀ j, ∀ᶠ k in atTop, ω ∉ E j k := by
  apply ae_all_iff.mpr
  intro j
  have hs : Summable fun k ↦ μ.real (E j k) := by
    apply ((sc.add (sn j)).add (sf j)).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [bd j] with k hk
    simpa [Real.norm_of_nonneg measureReal_nonneg] using hk
  apply ae_eventually_notMem
  simpa [measureReal_def] using hs.tsum_ofReal_ne_top

end Erdos66.StageBudget
