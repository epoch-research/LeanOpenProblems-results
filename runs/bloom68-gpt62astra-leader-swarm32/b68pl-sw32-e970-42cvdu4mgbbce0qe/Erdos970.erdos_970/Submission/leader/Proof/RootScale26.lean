import Mathlib
import Submission.Proof.JoinBT25

/-! # Converting the local Jacobsthal upper profile to real root units. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.RootScale26

open Real Filter Asymptotics
open scoped Topology

/-- Uniform floor-divisor estimates for the relevant third-to-half prime band. -/
theorem scale {β b : ℝ} (hb : 0 < b) (hβ : β < b) (N : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ p : ℕ, 0 < p → (p:ℝ) ≤ √(H:ℝ)*log H →
      N ≤ H / p ∧ 0 < log H - log p + β*log (log H) ∧
      log H - log p + β*log (log H) ≤ log (↑(H/p:ℕ) : ℝ) + b*log (log (↑(H/p:ℕ) : ℝ)) := by
  have hlog := (isLittleO_log_rpow_atTop (show 0<(1/6:ℝ) by norm_num)).eventuallyLE
  have hlog' := (isLittleO_log_rpow_atTop (show 0<(1:ℝ) by norm_num)).bound (show 0 < 1/(8*(|β|+1)) by positivity)
  have hH := (@tendsto_natCast_atTop_atTop ℝ _ _ _ _)
  have hLg := Real.tendsto_log_atTop.comp hH
  have hLL := Real.tendsto_log_atTop.comp hLg
  filter_upwards [hH.eventually_gt_atTop 1, hH.eventually hlog, hLg.eventually hlog',
      hLL.eventually_ge_atTop ((log 2 + b*log 4)/(b-β)), hLg.eventually_ge_atTop (12*(log 2 + log (N+1:ℝ))+10)] with H hH1 hpow hlog2 hll hl p hp hp'
  simp only [Function.comp_apply] at hlog2 hll hl
  have hl0 : 0 < log (H:ℝ) := by linarith [Real.log_nonneg (show (1:ℝ) ≤ N+1 by linarith [Nat.cast_nonneg (α:=ℝ) N]), Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hHpos := zero_lt_one.trans hH1
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have hp_up : (p:ℝ) ≤ (H:ℝ)^(2/3:ℝ) := by
    rw [sqrt_eq_rpow] at hp'
    rw [show (2/3:ℝ)=1/2+1/6 by norm_num, rpow_add hHpos]
    exact hp'.trans (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hHpos.le _),abs_of_pos hl0] using hpow) (by positivity))
  have hlogp := Real.log_le_log hp0 hp_up
  rw [Real.log_rpow hHpos] at hlogp
  let u := H/p
  have hfloor : (H:ℝ)/(p:ℝ) < (u:ℝ)+1 := by
    have : H < (u+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    exact (div_lt_iff₀ hp0).mpr (by exact_mod_cast this)
  have hxu : log H-log p ≤ log ((u:ℝ)+1) := by
    rw [← Real.log_div hHpos.ne' hp0.ne']; apply Real.log_le_log (by positivity) hfloor.le
  have hlN := Real.log_nonneg (show (1:ℝ) ≤ N+1 by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hl2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hun : N ≤ u := by
    have : Real.log (N+1:ℝ) ≤ log ((u:ℝ)+1) := by linarith
    exact_mod_cast (show (N:ℝ) ≤ u by linarith [(Real.log_le_log_iff (by positivity) (by positivity)).mp this])
  have hu : 0 < u := by
    by_contra! hn
    have : u=0 := by omega
    simp [this] at hxu; linarith
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hdiff : log H-log p ≤ log 2 + log (u:ℝ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact hxu.trans (Real.log_le_log (by positivity) (by linarith))
  have hu_low : log H/4 ≤ log (u:ℝ) := by linarith
  have hlu : log (log H) - log 4 ≤ log (log (u:ℝ)) := by
    rw [← Real.log_div hl0.ne' (by norm_num)]; exact Real.log_le_log (by positivity) hu_low
  have hbeta : log 2 + b * log 4 ≤ log (log H)*(b - β) := (div_le_iff₀ (sub_pos.mpr hβ)).mp hll
  have hhlog : |log (log H)| ≤ 1/(8*(|β|+1)) * log H := by simpa [Real.norm_eq_abs,Real.rpow_one,abs_of_pos hl0] using hlog2
  refine ⟨hun,?_,?_⟩
  · have hbad : |β * log (log H)| ≤ log H/8 := by
      rw [abs_mul]
      calc
        _ ≤ (|β|+1) * (1/(8*(|β|+1))*log H) := by gcongr; linarith
        _ = _ := by field_simp
    linarith [(abs_le.mp hbad).1]
  · change _ ≤ log (u:ℝ) + b * log (log (u:ℝ))
    linarith [mul_le_mul_of_nonneg_left hlu hb.le]

end Erdos970.RootScale26
