import Submission.LadderSetup

/-!
# Gain in the large-value threshold between successive rungs

Take the least power of `P` reaching `Y`. We work on the logarithmic scale,
multiplied by `L`, so that the gain from the threshold involves `√L * log Y`.
-/

noncomputable section
namespace ET
open MR Real Filter

namespace MG

lemma log_small : ∀ᶠ L : ℝ in atTop, 452 * log L ≤ √L := by
  filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/452)] with L h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _)] at h
  linarith [le_abs_self (log L)]

lemma scale {L : ℝ} (hL : 0 < L) : L * (1/√L) = √L := by
  rw [mul_one_div, div_eq_iff (sqrt_pos.mpr hL).ne', mul_self_sqrt hL.le]

/-- Here `x = log P` and `y = log Y`. Rounding the ratio up costs at most `L²`. -/
lemma choose_k {L x y : ℝ} (hL : 6 ≤ L) (hx : L ≤ x) (hx' : x ≤ L^2)
    (hy : L^3 ≤ y) (hy' : y ≤ L^12) :
    ∃ k : ℕ, (k:ℝ) ≤ L^12 ∧ y ≤ k*x ∧ k*x ≤ y + L^2 ∧ k*L ≤ 2*y := by
  have hL₁ : 1 ≤ L := by linarith
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 ≤ y := (by positivity : 0 ≤ L^3).trans hy
  let k := ⌈y/x⌉₊
  have hk : (k:ℝ)*x ≤ y + L^2 := by
    have h : (k:ℝ) ≤ y/x + 1 := (Nat.ceil_lt_add_one (div_nonneg hy₀ hx₀.le)).le
    refine (mul_le_mul_of_nonneg_right h hx₀.le).trans ?_
    rw [add_mul, div_mul_cancel₀ _ hx₀.ne', one_mul]
    exact add_le_add le_rfl hx'
  have hkL : (k:ℝ)*L ≤ 2*y := by
    have h : L^2 ≤ y := (pow_le_pow_right₀ hL₁ (by decide : 2 ≤ 3)).trans hy
    refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)).trans ?_
    linarith only [h, hk]
  refine ⟨k, ?_, (div_le_iff₀ hx₀).mp (Nat.le_ceil _), hk, hkL⟩
  have h : (k:ℝ)*2 ≤ k*L := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
  linarith only [h, hkL, hy']

/-- The logarithmic cost of the coefficient factor and `L^400`, scaled by `L`. -/
lemma amp_cost {L y : ℝ} {k : ℕ} (hL : 6 ≤ L) (hlog : 452 * log L ≤ √L)
    (hy : L^3 ≤ y) (hk : (k:ℝ) ≤ L^12) (hkL : (k:ℝ)*L ≤ 2*y) :
    L * (2*(k:ℝ)*log (4+2*(k:ℝ)) + 400*log L) ≤ √L * y := by
  have hL₁ : 1 ≤ L := by linarith
  have hLy : L ≤ y := (le_self_pow₀ hL₁ (by decide : 3 ≠ 0)).trans hy
  have h : 4+2*(k:ℝ) ≤ L^13 := by
    rw [pow_succ]
    linarith only [hk, one_le_pow₀ hL₁ (n := 12),
      mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ L^12)]
  have hcost : log (4+2*(k:ℝ)) ≤ 13 * log L :=
    (log_le_log (by positivity) h).trans_eq (by rw [log_pow, Nat.cast_ofNat])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlog (zero_le_one.trans (hL₁.trans hLy)))
  have hl := log_nonneg hL₁
  linarith only [mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ (k:ℝ)*L),
    mul_le_mul_of_nonneg_right hkL hl, mul_le_mul_of_nonneg_right hLy hl]

/-- Use half of the current threshold term to cover `E`, the other half for
rounding and the threshold at the next rung. Here `u = k * log P`. -/
lemma log_gain {c L y u E : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hs : 2 + c ≤ √L)
    (hy : L^3 ≤ y) (hu : y ≤ u) (hu' : u ≤ y + L^2) (hE : L * E ≤ √L * y) :
    2*((1/√(L^4) - c/2)*y) + E ≤ 2*((1/√L - c/2)*u) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hy₀ : 0 ≤ y := (by positivity : 0 ≤ L^3).trans hy
  have hnext : L * (1/√(L^4)) ≤ 1 := by
    rw [show L^4 = (L^2)^2 by ring, sqrt_sq (sq_nonneg _), mul_one_div,
      div_le_one (by positivity)]
    exact le_self_pow₀ hL (by decide)
  have hround : c*L*u ≤ c*L*y + c*y := by
    linarith only [mul_le_mul_of_nonneg_left hu' (mul_nonneg hc.le hL₀.le),
      mul_le_mul_of_nonneg_left hy hc.le]
  refine le_of_mul_le_mul_left ?_ hL₀
  linarith only [hE, hround, mul_le_mul_of_nonneg_right hs hy₀,
    mul_le_mul_of_nonneg_right hnext hy₀, mul_le_mul_of_nonneg_left hu (sqrt_nonneg L),
    congrArg (· * u) (scale hL₀)]

lemma cut_small {c L P : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hs : 3/c ≤ √L)
    (hlog : 452 * log L ≤ √L) (hP : exp L ≤ P) : (cut c L P)^2 * L^90 ≤ 1 := by
  have hL₀ := zero_lt_one.trans_le hL
  have hx := (le_log_iff_exp_le ((exp_pos _).trans_le hP)).mpr hP
  have hc' : 3 * (1/√L) ≤ c := by
    rw [mul_one_div, div_le_iff₀ (sqrt_pos.mpr hL₀), mul_comm]
    exact (div_le_iff₀ hc).mp hs
  have h : √L ≤ log P * (1/√L) :=
    (scale hL₀).ge.trans (mul_le_mul_of_nonneg_right hx (by positivity))
  unfold cut
  apply (log_le_log_iff (by positivity) zero_lt_one).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_exp, log_pow, log_one]
  push_cast
  linarith only [h, hlog, log_nonneg hL, mul_le_mul_of_nonneg_right hc' (hL₀.le.trans hx)]

end MG

namespace MR

theorem gains_eventually (c : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in Filter.atTop, Gains c L := by
  filter_upwards [eventually_ge_atTop (6:ℝ), MG.log_small,
    tendsto_sqrt_atTop.eventually_ge_atTop (3/c),
    tendsto_sqrt_atTop.eventually_ge_atTop (2+c)] with L hL hlog hs hs'
  have hL₁ : 1 ≤ L := by linarith
  refine ⟨fun _ hP ↦ MG.cut_small hc hL₁ hs hlog hP, ?_⟩
  intro P Y hP hP' hY hY'
  have hP₀ := (exp_pos _).trans_le hP
  have hY₀ := (exp_pos _).trans_le hY
  have hy := (le_log_iff_exp_le hY₀).mpr hY
  obtain ⟨k, hk, hlow, hupp, hkL⟩ :=
    MG.choose_k hL ((le_log_iff_exp_le hP₀).mpr hP) ((log_le_iff_le_exp hP₀).mpr hP')
      hy ((log_le_iff_le_exp hY₀).mpr hY')
  refine ⟨k, hk, ?_, ?_⟩
  · apply (log_le_log_iff hY₀ (pow_pos hP₀ k)).mp
    rwa [log_pow]
  have hcost := MG.amp_cost hL hlog hy hk hkL
  have h := MG.log_gain hc hL₁ hs' hy hlow hupp hcost
  unfold cut
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  simp only [log_pow, log_exp, Nat.cast_mul, Nat.cast_ofNat]
  rw [add_assoc]
  exact h.trans_eq (by ring)

end MR
end ET
