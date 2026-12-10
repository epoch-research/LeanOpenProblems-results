import Submission.Proof.BufferReady
import Submission.Proof.BufferScheduleBounds
import Submission.Proof.BufferScheduleRates

/-! # A single fixed schedule for the buffered descent and its root

The degree and all parameter functions are chosen before the root length.
The seed threshold depends on the degree, not on the root length, width,
or any of the rows. All eventual statements here are for real `X → +∞`.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Filter Real Parity Tower
open scoped Topology
noncomputable section
namespace Schedule

/-- Readiness with the *unit* coefficients in both the active and bottom cases. -/
theorem eventually_ready : ∀ᶠ X : ℝ in atTop, Ready j X (V X) (Y X) (h X) := by
  obtain ⟨T₀, hseed⟩ := eventually_atTop.mp (Buffer.high_seed_sifted j)
  have hbottom : Tendsto (fun X => (massConst j + 2) * (V X^5 * bottomRate X)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_bottom_budget.const_mul (massConst j + 2)
  filter_upwards [eventually_scales, tendsto_V.eventually_ge_atTop b,
    tendsto_Y.eventually_ge_atTop (max T₀ 2), eventually_cut_room (log discreteThreshold),
    tendsto_seed_budget.eventually_lt_const zero_lt_one, hbottom.eventually_lt_const zero_lt_one]
    with X hsc hb hlarge hcut hactive hbottom
  obtain ⟨hh, hr, hstrip, hord, _, _⟩ := hsc
  have hV := (by norm_num [b] : 0 < b).trans_le hb
  have hY := (le_max_right T₀ 2).trans hlarge
  have hH : 0 ≤ H X := by rw [H_eq]; linarith only [hh]
  refine ⟨hh, hr, hstrip, hord, ?_, ?_, ?_⟩
  · intro T ht _ hact
    have ht₀ := zero_lt_two.trans_le ht
    apply (log_le_log_iff (zero_lt_two.trans_le two_le_discreteThreshold) (rpow_pos_of_pos ht₀ _)).mp
    rw [log_rpow ht₀, one_div_mul_eq_div, le_div_iff₀ hV]
    exact hcut.trans hact
  · intro T u ht htX _ huV hact P hP d hd hc a m hlen σ hσ
    have ht₀ := zero_lt_two.trans_le ht
    have hlog : log T ≤ L X := log_le_log ht₀ htX
    have hl := hY.trans hact
    have hVT : 256 * log (log T) ≤ V X :=
      mul_le_mul_of_nonneg_left (log_le_log (zero_lt_two.trans_le hl) hlog) (by norm_num)
    have hcutT : T^(1/V X) ≤ bracketCutoff T :=
      rpow_le_rpow_of_exponent_le (one_le_two.trans ht)
        (one_div_le_one_div_of_le (mul_pos (by norm_num) (log_pos (one_lt_two.trans_le hl))) hVT)
    have hthreshold := (le_max_left T₀ 2).trans hlarge
    have hT₀ : T₀ ≤ T := by linarith only [hthreshold, hact, log_le_sub_one_of_pos ht₀]
    have hw : H X ≤ log T/2 := by linarith only [hr, hact, hH]
    exact (hseed T hT₀ (hP.trans (Nat.primesLE_mono (Nat.floor_mono hcutT))) hd hc a m hlen hσ
        (zero_lt_one.trans_le hh) hw).trans
      (seed_error_le_unit j ht hlog (zero_lt_two.trans_le hY) hact (zero_lt_one.trans_le hh) hb huV hactive.le)
  · intro T u ht htX _ huV hbot
    have hL := (log_pos (one_lt_two.trans_le ht)).trans_le (log_le_log (zero_lt_two.trans_le ht) htX)
    exact bottom_le_unit j ht hL hbot hb huV hbottom.le

/-- The size, parameter, and actual prime cut used when entering the tree. -/
structure RootFeasible (X V Y H s z : ℝ) : Prop where
  two_le_length : 2 ≤ X
  half_log : Y/2 ≤ log X
  square : (1+H)^2 ≤ log X
  two_le_param : 2 ≤ s
  param_le : s ≤ V
  buffer : buffered X s H
  cut : X^(1/s) = z

/-- For `z = exp(L/2-H)` the parameter is at most four once `4*H ≤ L`.
The denominator defining `s` is strictly positive, and the cut equality is exact. -/
theorem eventually_root : ∀ᶠ X : ℝ in atTop, RootFeasible X (V X) (Y X) (H X) (s X) (z X) := by
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_scales, tendsto_V.eventually_ge_atTop 4] with X hX hsc hV
  obtain ⟨hh, _, _, _, hsq, hYL⟩ := hsc
  have hL : 0 < L X := log_pos (one_lt_two.trans_le hX)
  have hH : 0 ≤ H X := by rw [H_eq]; linarith only [hh]
  have hscale := hsq.trans hYL
  have h4 : 4*H X ≤ L X := by nlinarith only [hscale, sq_nonneg (H X - 1)]
  have ha : 0 < L X/2 - H X := by linarith only [h4,hL]
  have hparam : 2 ≤ s X := (le_div_iff₀ ha).mpr (by linarith only [hH])
  have hs4 : s X ≤ 4 := (div_le_iff₀ ha).mpr (by linarith only [h4])
  have hcut : 1/s X * L X = L X/2 - H X := by rw [s, one_div, inv_div, div_mul_cancel₀ _ hL.ne']
  refine ⟨hX, (show Y X/2 ≤ L X by linarith only [hYL,hL]), hscale, hparam, hs4.trans hV, ?_, ?_⟩
  · change 2*(1/s X * L X) + H X ≤ L X
    rw [hcut]; linarith only [hH]
  · rw [rpow_def_of_pos (zero_lt_two.trans_le hX), mul_comm (log X)]
    exact congrArg exp hcut

/-- The same choices satisfy both interfaces simultaneously. -/
theorem eventually_ready_root : ∀ᶠ X : ℝ in atTop,
    Ready j X (V X) (Y X) (h X) ∧ RootFeasible X (V X) (Y X) (H X) (s X) (z X) :=
  eventually_ready.and eventually_root

end Schedule

/-- Existential fixed-degree interface. The radius tends to infinity while
its squared-to-log ratio tends to zero; neither limit requires varying the degree. -/
theorem exists_fixed_schedule : ∃ j : ℕ, 1 ≤ j ∧
    let H := fun X => radius j (Schedule.h X)
    let s := fun X => log X / (log X/2 - H X)
    let z := fun X => exp (log X/2 - H X)
    Tendsto H atTop atTop ∧ Tendsto (fun X => H X ^ 2 / log X) atTop (𝓝 0) ∧
    ∀ᶠ X : ℝ in atTop, Ready j X (Schedule.V X) (Schedule.Y X) (Schedule.h X) ∧
      Schedule.RootFeasible X (Schedule.V X) (Schedule.Y X) (H X) (s X) (z X) :=
  ⟨Schedule.j, Schedule.one_le_j, Schedule.tendsto_H, Schedule.tendsto_H_sq_div_L,
    Schedule.eventually_ready_root⟩

end
end Erdos970.Research.Brun.Edge.Buffer
