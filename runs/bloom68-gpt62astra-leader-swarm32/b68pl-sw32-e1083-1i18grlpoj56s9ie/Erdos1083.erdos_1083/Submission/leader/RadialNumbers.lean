import Mathlib

/-! Numerical scales for radial estimates, valid for all sufficiently large natural `n`. -/

noncomputable section

namespace Erdos1083.RadialScope

open Filter

/-- The exponent reserved to absorb the logarithm and fixed constants. -/
def loss (ξ : ℝ) : ℝ := min (ξ / 3) (1 / 12)

/-- The integral radius whose cube covers `n`. -/
noncomputable def radius (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊

/-- The integral budget at the intermediate exponent. -/
noncomputable def budget (ξ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (2 / 3 + loss ξ)⌉₊

private theorem loss_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < loss ξ :=
  lt_min (by positivity) (by norm_num)

/-- Any positive gap between exponents eventually absorbs a fixed multiplier. -/
private theorem eventually_absorb (K : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  apply Filter.Eventually.natCast_atTop (p := fun x : ℝ => K * x ^ a ≤ x ^ b)
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop K,
    eventually_gt_atTop (0 : ℝ)] with x hK hx
  calc
    K * x ^ a ≤ x ^ (b - a) * x ^ a := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hx.le _)
    _ = x ^ b := by rw [← Real.rpow_add hx, sub_add_cancel]

private theorem ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]

private theorem radius_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ radius n ∧ n ≤ (radius n) ^ 3 ∧ radius n ≤ n ∧
      (radius n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hroot := Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hr : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (radius n : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp (hroot.trans hr), ?_, ?_, ?_⟩
  · have hc := pow_le_pow_left₀ (Real.rpow_nonneg hn₀ _) hr 3
    rw [← Real.rpow_mul_natCast hn₀] at hc
    norm_num at hc
    exact_mod_cast hc
  · apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1 / 3 : ℝ) ≤ 1)
  · calc
      (radius n : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_le_two_mul hroot) _
      _ = 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [mul_pow, ← Real.rpow_mul_natCast hn₀]; norm_num

/-- Bound the integral binary logarithm on every smaller radius by a small real power of `n`. -/
private theorem log2_bound {r n : ℕ} (hr : r ≤ n) (hn : 1 ≤ (n : ℝ)) {d : ℝ} (hd : 0 < d) :
    (r.log2 : ℝ) + 1 ≤ (1 / d / Real.log 2 + 1) * (n : ℝ) ^ d := by
  have hl : r.log2 ≤ n.log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hr
  have hlog : (r.log2 : ℝ) ≤ Real.log n / Real.log 2 :=
    (Nat.cast_le.mpr hl).trans (Real.log2_le_logb n)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (r.log2 : ℝ) + 1 ≤ Real.log n / Real.log 2 + 1 := add_le_add hlog le_rfl
    _ ≤ ((n : ℝ) ^ d / d) / Real.log 2 + (n : ℝ) ^ d := add_le_add
      (div_le_div_of_nonneg_right (Real.log_le_rpow_div (Nat.cast_nonneg n) hd) htwo.le)
      (Real.one_le_rpow hn hd.le)
    _ = _ := by ring

/-- Simultaneous radius and budget estimates, with no restrictions on the fixed natural constants. -/
theorem eventually_numbers {ξ : ℝ} (hξ : 0 < ξ) (A C T : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < n ∧ 1 ≤ radius n ∧ n ≤ (radius n) ^ 3 ∧
      (radius n) ^ 2 ≤ budget ξ n ∧
      200 * (54 + 12 * C) * (radius n) ^ 2 * ((radius n).log2 + 1) ≤ budget ξ n ∧
      100 * A * budget ξ n ≤ n ∧ T * (budget ξ n + 1) + T ≤ ⌊(n : ℝ) ^ (2 / 3 + ξ)⌋₊ := by
  let d := loss ξ / 2
  let K : ℝ := 200 * (54 + 12 * (C : ℝ))
  let L := 1 / d / Real.log 2 + 1
  have hδ := loss_pos hξ
  have hd : 0 < d := half_pos hδ
  have hg : (2 / 3 : ℝ) + d < 2 / 3 + loss ξ := by dsimp [d]; linarith
  have hlin : 2 / 3 + loss ξ < 1 := by linarith [show loss ξ ≤ 1 / 12 from min_le_right _ _]
  have hout : 2 / 3 + loss ξ < 2 / 3 + ξ := by linarith [show loss ξ ≤ ξ / 3 from min_le_left _ _]
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_absorb (K * 4 * L) hg,
    eventually_absorb (200 * (A : ℝ)) hlin, eventually_absorb (4 * (T : ℝ)) hout]
    with n hn hlog hA hT
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  obtain ⟨hr₁, hc, hrn, hrsq⟩ := radius_bounds hn
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hl : ((radius n).log2 : ℝ) + 1 ≤ L * (n : ℝ) ^ d := log2_bound hrn hn₁ hd
  have hheavy : 200 * (54 + 12 * C) * (radius n) ^ 2 * ((radius n).log2 + 1) ≤ budget ξ n := by
    have h : K * (radius n : ℝ) ^ 2 * (((radius n).log2 : ℝ) + 1) ≤ (budget ξ n : ℝ) := calc
      _ ≤ K * (4 * (n : ℝ) ^ (2 / 3 : ℝ)) * (L * (n : ℝ) ^ d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrsq hK) hl (by positivity) (mul_nonneg hK (by positivity))
      _ = (K * 4 * L) * (n : ℝ) ^ ((2 / 3 : ℝ) + d) := by rw [Real.rpow_add hn₀]; ring
      _ ≤ _ := hlog.trans (Nat.le_ceil _)
    dsimp only [K] at h
    exact_mod_cast h
  have hp : 1 ≤ (n : ℝ) ^ (2 / 3 + loss ξ) := Real.one_le_rpow hn₁ (by linarith)
  have hb : (budget ξ n : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 + loss ξ) := ceil_le_two_mul hp
  refine ⟨by omega, hr₁, hc, ?_, hheavy, ?_, ?_⟩
  · calc
      (radius n) ^ 2 ≤ 200 * (54 + 12 * C) * (radius n) ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 200 * (54 + 12 * C) * (radius n) ^ 2 * ((radius n).log2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ ≤ _ := hheavy
  · have h : 100 * (A : ℝ) * (budget ξ n : ℝ) ≤ (n : ℝ) := calc
      _ ≤ 100 * (A : ℝ) * (2 * (n : ℝ) ^ (2 / 3 + loss ξ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (200 * (A : ℝ)) * (n : ℝ) ^ (2 / 3 + loss ξ) := by ring
      _ ≤ _ := by simpa only [Real.rpow_one] using hA
    exact_mod_cast h
  · apply Nat.le_floor
    push_cast
    calc
      (T : ℝ) * ((budget ξ n : ℝ) + 1) + (T : ℝ) = (T : ℝ) * ((budget ξ n : ℝ) + 2) := by ring
      _ ≤ (T : ℝ) * (4 * (n : ℝ) ^ (2 / 3 + loss ξ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = (4 * (T : ℝ)) * (n : ℝ) ^ (2 / 3 + loss ξ) := by ring
      _ ≤ _ := hT

/-- Uniform plane estimate: the gap `loss ξ / 3` absorbs the multiplier independently of `s`. -/
theorem eventually_plane {ξ : ℝ} (hξ : 0 < ξ) (C₀ : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ s : ℕ, (s : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
      C₀ * ((s : ℝ) + 1) ^ (1 + loss ξ) ≤ (budget ξ n : ℝ) := by
  have hδ := loss_pos hξ
  have he : 0 ≤ 1 + loss ξ := by linarith
  have hgap : (2 / 3 : ℝ) * (1 + loss ξ) < 2 / 3 + loss ξ := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_absorb (|C₀| * (2 : ℝ) ^ (1 + loss ξ)) hgap] with n hn hK
  intro s hs
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hp := Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hs' : (s : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by linarith
  have hs₀ : 0 ≤ (s : ℝ) + 1 := by positivity
  calc
    C₀ * ((s : ℝ) + 1) ^ (1 + loss ξ) ≤ |C₀| * (2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (1 + loss ξ) :=
      mul_le_mul (le_abs_self _) (Real.rpow_le_rpow hs₀ hs' he) (Real.rpow_nonneg hs₀ _) (abs_nonneg _)
    _ = (|C₀| * (2 : ℝ) ^ (1 + loss ξ)) * (n : ℝ) ^ ((2 / 3 : ℝ) * (1 + loss ξ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), mul_assoc]
    _ ≤ _ := hK.trans (Nat.le_ceil _)

end Erdos1083.RadialScope
