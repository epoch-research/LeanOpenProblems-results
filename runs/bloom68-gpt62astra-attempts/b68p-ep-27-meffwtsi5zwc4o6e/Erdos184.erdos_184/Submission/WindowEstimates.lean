import Submission.Band
import Submission.Score

/-! Numerical estimates for selecting and dividing a degree window. -/

namespace EG.WindowProof

open Filter

/-- Any positive power eventually absorbs a fixed multiple of a power of the logarithm. -/
private lemma log_budget {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, c * Real.log x ^ k ≤ x ^ δ := by
  have he := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).bound (one_div_pos.mpr hc)
  filter_upwards [eventually_ge_atTop (1 : ℝ), he] with x hx h
  have hl := Real.log_nonneg hx
  have hx₀ := zero_le_one.trans hx
  simp only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl k),
    Real.norm_of_nonneg (Real.rpow_nonneg hx₀ δ), one_div_mul_eq_div] at h
  simpa only [mul_comm] using (le_div_iff₀ hc).mp h

/-- After increasing the exponent, even the score weight times polylogarithmic factors fits. -/
private lemma weight_budget {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, c * w (x ^ a) * Real.log x ^ k ≤ x ^ b := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop ha).eventually_ge_atTop 3,
    log_budget (c := c * 8 * a^2) (by positivity) (sub_pos.mpr hab) (k + 2)] with x hx hx₃ h
  have hx₀ := zero_lt_one.trans_le hx
  have hw := w_le_eight_mul_log_sq hx₃
  rw [Real.log_rpow hx₀] at hw
  calc
    _ ≤ c * (8 * x ^ a * (a * Real.log x) ^ 2) * Real.log x ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hc.le) (pow_nonneg (Real.log_nonneg hx) _)
    _ = x ^ a * (c * 8 * a^2 * Real.log x ^ (k + 2)) := by rw [pow_add]; ring
    _ ≤ x ^ a * x ^ (b - a) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx₀.le _)
    _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring

/-- Error budget for extracting the seed population from a long cycle. -/
theorem eventually_seed : ∀ᶠ n : ℝ in atTop,
    n / Real.log n ^ 3 + w (n ^ (1 / bandR)) ≤ n / (96 * Real.log n ^ 2) := by
  have hR := one_lt_bandR
  have ha : 0 < 1 / bandR := one_div_pos.mpr (zero_lt_one.trans hR)
  have hab : 1 / bandR < 1 := (div_lt_one (zero_lt_one.trans hR)).2 hR
  filter_upwards [eventually_ge_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 192,
    weight_budget (c := 192) (by norm_num) ha hab 2] with n hn hL hw
  rw [Real.rpow_one] at hw
  have hL₀ : 0 < Real.log n := by linarith only [hL]
  have h₁ : w (n ^ (1 / bandR)) ≤ n / (192 * Real.log n ^ 2) :=
    (le_div_iff₀ (by positivity)).2 (by linarith only [hw])
  have h₂ : n / Real.log n ^ 3 ≤ n / (192 * Real.log n ^ 2) :=
    div_le_div_of_nonneg_left hn (by positivity) (by
      simpa only [pow_succ (Real.log n) 2, mul_comm (Real.log n ^ 2)] using
        mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log n)))
  calc
    _ ≤ n / (192 * Real.log n ^ 2) + n / (192 * Real.log n ^ 2) := add_le_add h₂ h₁
    _ = _ := by field_simp; ring

private lemma bandR_lt_cutoff : bandR < 1.01 := by
  apply lt_of_pow_lt_pow_left₀ 128 (by norm_num)
  rw [bandR, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Uniform estimates for *all* scales allowed by the lower bound of `DegreeBandBounds`. -/
theorem eventually_scales (Q : ℝ) : ∀ᶠ n : ℝ in atTop,
    ∀ d : ℝ, Real.exp (Real.sqrt (Real.log n)) ≤ d →
      let q := d ^ (1 / 1000 : ℝ)
      max Q 16 ≤ q ∧ 1 + Real.log n ≤ q ∧ 2 * Real.log n ^ 3 ≤ q ∧
        2 * w (d ^ bandR) ≤ d ^ (1.01 : ℝ) := by
  have hδ : 0 < (1 / 1000 : ℝ) := by norm_num
  have good : ∀ᶠ d : ℝ in atTop, max Q 16 ≤ d ^ (1 / 1000 : ℝ) ∧
      2 * Real.log d ^ 6 ≤ d ^ (1 / 1000 : ℝ) ∧ 2 * w (d ^ bandR) ≤ d ^ (1.01 : ℝ) := by
    filter_upwards [(tendsto_rpow_atTop hδ).eventually_ge_atTop (max Q 16),
      log_budget (c := 2) (by norm_num) hδ 6, weight_budget (c := 2) (by norm_num)
        (zero_lt_one.trans one_lt_bandR) bandR_lt_cutoff 0] with d hq hlog hw
    exact ⟨hq, hlog, by simpa using hw⟩
  obtain ⟨D, hD⟩ := eventually_atTop.mp good
  have grow : Tendsto (fun n : ℝ ↦ Real.exp (Real.sqrt (Real.log n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [grow.eventually_ge_atTop D, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with n hn hL d hd
  obtain ⟨hq, hlog, hw⟩ := hD d (hn.trans hd)
  have hroot : Real.sqrt (Real.log n) ≤ Real.log d := by
    simpa using Real.log_le_log (Real.exp_pos _) hd
  have hL₂ : Real.log n ≤ Real.log d ^ 2 := (Real.sq_sqrt (zero_le_one.trans hL)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2)
  have hmass : 2 * Real.log n ^ 3 ≤ d ^ (1 / 1000 : ℝ) := calc
    _ ≤ 2 * (Real.log d ^ 2) ^ 3 := by gcongr
    _ = 2 * Real.log d ^ 6 := by ring
    _ ≤ _ := hlog
  exact ⟨hq, (by linarith only [hL, le_self_pow₀ hL (by decide : 3 ≠ 0), hmass]), hmass, hw⟩

/-- Rounding both cutoffs still leaves a factor `8*q` between them. -/
theorem cutoffs {d : ℝ} (hd : 0 ≤ d) (hq : 16 ≤ d ^ (1 / 1000 : ℝ)) :
    let q := d ^ (1 / 1000 : ℝ)
    let t := ⌈d ^ (1.01 : ℝ)⌉₊
    let u := ⌈d ^ (1.02 : ℝ)⌉₊
    3 ≤ t ∧ 8 * (t : ℝ) * q ≤ u ∧ (u : ℝ) ≤ 2 * q ^ 1020 := by
  intro q t u
  have hq₁ : 1 ≤ q := (by norm_num : (1:ℝ) ≤ 16).trans hq
  have he₁ : q ^ 1010 = d ^ (1.01 : ℝ) := by
    rw [show q = d ^ (1 / 1000 : ℝ) from rfl, ← Real.rpow_mul_natCast hd]; norm_num
  have he₂ : q ^ 1020 = d ^ (1.02 : ℝ) := by
    rw [show q = d ^ (1 / 1000 : ℝ) from rfl, ← Real.rpow_mul_natCast hd]; norm_num
  have ht : (t : ℝ) ≤ 2 * q ^ 1010 := by
    change (⌈d ^ (1.01 : ℝ)⌉₊ : ℝ) ≤ _
    rw [← he₁]
    have h := Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hq₁) 1010)
    linarith only [h, one_le_pow₀ hq₁ (n := 1010)]
  have htu : 8 * (t : ℝ) * q ≤ u := calc
    _ ≤ 8 * (2 * q ^ 1010) * q := by gcongr
    _ = 16 * q ^ 1011 := by rw [pow_succ q 1010]; ring
    _ ≤ q ^ 9 * q ^ 1011 := mul_le_mul_of_nonneg_right (hq.trans (le_self_pow₀ hq₁ (by decide)))
      (pow_nonneg (zero_le_one.trans hq₁) _)
    _ = q ^ 1020 := (pow_add q 9 1011).symm
    _ ≤ u := he₂.le.trans (Nat.le_ceil _)
  refine ⟨?_, htu, ?_⟩
  · have h : (3 : ℝ) ≤ (t : ℝ) := (by norm_num : (3 : ℝ) ≤ 16).trans
      (hq.trans ((le_self_pow₀ hq₁ (by decide : 1010 ≠ 0)).trans (he₁.le.trans (Nat.le_ceil _))))
    exact_mod_cast h
  · change (⌈d ^ (1.02 : ℝ)⌉₊ : ℝ) ≤ _
    rw [← he₂]
    have h := Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hq₁) 1020)
    linarith only [h, one_le_pow₀ hq₁ (n := 1020)]

end EG.WindowProof
