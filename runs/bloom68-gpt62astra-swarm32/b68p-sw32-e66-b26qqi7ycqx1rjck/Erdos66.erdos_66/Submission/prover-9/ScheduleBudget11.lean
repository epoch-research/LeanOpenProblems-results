import Submission.StageBudget11
import Submission.GatedExponent11

/-! # Entropy-budget discharge from the rolling stage scales -/

open Filter Finset
open scoped Topology
namespace Erdos66.ScheduleBudget
open StageBudget

lemma log_place_linear (r : ℕ → ℕ) (hr : ∀ j, 2 ≤ r j) (k : ℕ) :
    (k:ℝ)*Real.log 2 ≤ Real.log ((∏ j ∈ range k, r j : ℕ):ℝ) := by
  have h : (2:ℕ)^k ≤ ∏ j ∈ range k, r j := by
    simpa using (prod_le_prod' (s := range k) (f := fun _ => 2) (g := r) (fun i _ ↦ hr i))
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h

lemma superlog_of_sqrt {S : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ k : ℕ in atTop, Real.sqrt k * c ≤ S k) : Superlog S := by
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < S k := by
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with k hk hkp
    exact lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hkp)) hc) hk
  refine ⟨hpos,?_⟩
  have ht : Tendsto (fun k : ℕ ↦ Real.log k / Real.sqrt k) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow, Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/(2:ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun k : ℕ ↦ (Real.log k / Real.sqrt k) / c) atTop (𝓝 0) by simpa using ht.div_const c)
  · filter_upwards [hpos] with k hk
    exact div_nonneg (Real.log_natCast_nonneg k) hk.le
  · filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with k hk hkp
    rw [div_div]
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg k)
      (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hkp)) hc) hk

lemma superlog_top {S : ℕ → ℝ} (hS : Superlog S) : Tendsto S atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hS.pos, hS.growth.eventually_lt_const zero_lt_one] with k hk h
  simpa [Pi.le_def] using ((div_lt_iff₀ hk).mp h).le

lemma root_budget {L w K g A B : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hupper : L ≤ A*g*w) (hslow : g*K ≤ B*Real.sqrt L) :
    K*Real.sqrt L ≤ A*B*w := by
  apply le_of_mul_le_mul_right (a := Real.sqrt L) _ (Real.sqrt_pos.mpr hL)
  calc
    _ = K*L := by rw [mul_assoc, Real.mul_self_sqrt hL.le]
    _ ≤ K*(A*g*w) := mul_le_mul_of_nonneg_left hupper hK
    _ = (g*K)*(A*w) := by ring
    _ ≤ (B*Real.sqrt L)*(A*w) := mul_le_mul_of_nonneg_right hslow (mul_nonneg hA hw)
    _ = _ := by ring

structure Scales (L w g K : ℕ → ℝ) : Prop where
  data : ∃ c A B : ℝ, 0 < c ∧ 0 < A ∧ 0 < B ∧ ∀ᶠ k : ℕ in atTop,
    (k:ℝ)*c ≤ L k ∧ 0 < w k ∧ 1 ≤ K k ∧ L k ≤ A*g k*w k ∧ g k*K k ≤ B*Real.sqrt (L k)

lemma scales_of_log_slow {L w g K : ℕ → ℝ} {c A B : ℝ} (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (h : ∀ᶠ k : ℕ in atTop, (k:ℝ)*c ≤ L k ∧ 0 < w k ∧ 1 ≤ K k ∧ L k ≤ A*g k*w k ∧
      g k*K k ≤ B*Real.sqrt (Real.log (L k))) : Scales L w g K := by
  refine ⟨c,A,B,hc,hA,hB,?_⟩
  filter_upwards [h] with k hk
  have hL : 0 ≤ L k := le_trans (mul_nonneg k.cast_nonneg hc.le) hk.1
  exact ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Real.log_le_self hL)) hB.le)⟩

lemma Scales.limits {L w g K : ℕ → ℝ} (h : Scales L w g K) :
    Superlog L ∧ Superlog w ∧ Tendsto (fun k ↦ K k / w k) atTop (𝓝 0) := by
  obtain ⟨c,A,B,hc,hA,hB,hs⟩ := h.data
  have hl := superlog_of_linear hc (hs.mono fun k h ↦ h.1)
  have hr : ∀ᶠ k in atTop, K k * Real.sqrt (L k) ≤ A*B*w k := by
    filter_upwards [hs,hl.pos] with k h hL
    exact root_budget hL h.2.1.le (le_trans zero_le_one h.2.2.1) hA.le h.2.2.2.1 h.2.2.2.2
  have hr' : ∀ᶠ k : ℕ in atTop, Real.sqrt k * (Real.sqrt c / (A*B)) ≤ w k := by
    filter_upwards [hs,hr] with k h h'
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hA hB), ← Real.sqrt_mul k.cast_nonneg]
    calc
      _ ≤ Real.sqrt (L k) := Real.sqrt_le_sqrt h.1
      _ ≤ K k * Real.sqrt (L k) := by
        simpa using mul_le_mul_of_nonneg_right h.2.2.1 (Real.sqrt_nonneg (L k))
      _ ≤ w k*(A*B) := by simpa [mul_comm (w k)] using h'
  have hW := superlog_of_sqrt (show 0 < Real.sqrt c / (A*B) by positivity) hr'
  refine ⟨hl,hW,?_⟩
  have ht := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (superlog_top hl))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun k ↦ (A*B) * (Real.sqrt (L k))⁻¹) atTop (𝓝 0) by simpa using ht.const_mul (A*B))
  · filter_upwards [hs] with k h
    exact div_nonneg (le_trans zero_le_one h.2.2.1) h.2.1.le
  · filter_upwards [hs,hr,hl.pos] with k h hr hL
    rwa [← div_eq_mul_inv, div_le_div_iff₀ h.2.1 (Real.sqrt_pos.mpr hL)]

theorem Scales.vanish {L w g K : ℕ → ℝ} (h : Scales L w g K) {d : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hd : ∀ᶠ k in atTop, 0 ≤ d k ∧ d k ≤ Real.exp (-r*w k)) (A : ℝ) :
    Tendsto (fun k ↦ d k * Real.exp (A*K k)) atTop (𝓝 0) :=
  GatedExponent.sparse_exp_vanish hr (superlog_top h.limits.2.1) h.limits.2.2 hd A

end Erdos66.ScheduleBudget
