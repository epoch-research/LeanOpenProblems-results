import FormalConjecturesUtil

/-!
# Determinant control for the odd block construction

With any column sum `s ≥ 1`, the error term `((1/2)/s)^(2*p+1)` tends to zero.
Choose `p` first and then control the input determinant sufficiently closely to one.
-/

open Filter
open scoped Topology

namespace Erdos1Construction

theorem block_control (s ε : ℚ) (hs : 1 ≤ s) (he : 0 < ε) :
    ∃ (p : ℕ) (η : ℚ), 0 < p ∧ 0 < η ∧ ∀ x : ℚ, 0 < x → x ≤ 1 + η →
      0 < x ^ (2*p+1) * (1+((1/2:ℚ)/s)^(2*p+1)) ∧
        x ^ (2*p+1) * (1+((1/2:ℚ)/s)^(2*p+1)) ≤ 1+ε := by
  have hs' : 0 < s := by linarith
  have hpos : 0 ≤ (1 / 2 : ℚ) / s := by positivity
  have hlt : (1 / 2 : ℚ) / s < 1 := (div_lt_iff₀ hs').2 (by linarith)
  have ht1 := tendsto_pow_atTop_nhds_zero_of_lt_one hpos hlt
  have hstep : Tendsto (fun p : ℕ => 2 * p + 1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun p hp => by omega
  obtain ⟨p, hp, he'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((ht1.comp hstep).eventually_lt_const he)).exists
  let m := 2*p+1
  let g := 1+((1/2:ℚ)/s)^m
  have hg : 0 < g := by dsimp [g]; positivity
  have hge : g < 1 + ε := by
    dsimp [g, m]
    exact add_lt_add_right he' _
  have hcont : ContinuousAt (fun y : ℚ => (1 + y)^m * g) 0 := by fun_prop
  have ht2 := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℚ) by norm_num)
    (show (1/2:ℚ) < 1 by norm_num)
  have ht3 := hcont.tendsto.comp ht2
  have hy : ((fun y : ℚ => (1 + y)^m * g) 0) < 1 + ε := by simpa using hge
  obtain ⟨k, hk⟩ := (ht3.eventually_lt_const hy).exists
  refine ⟨p, (1/2:ℚ)^k, hp, by positivity, ?_⟩
  intro x hx hx'
  change 0 < x^m * g ∧ x^m*g ≤ 1+ε
  exact ⟨mul_pos (pow_pos hx _) hg,
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hx' m) hg.le).trans hk.le⟩

end Erdos1Construction
