import FormalConjecturesUtil

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Choosing the finite scale for every sufficiently large cardinality

`scale n` is one more than the integer 1024th root of `n`. It does not depend on
any of the constants in `eventually_exists_scale`. Powers in the cardinality
bounds are natural powers; error budgets are divided in `ℝ`, not in `ℕ`.
-/

open Filter
open scoped Topology

namespace Route713

-- Allow the fixed rounding constant `2 ^ 1024` in natural-number comparisons.
set_option exponentiation.threshold 1024

/-- Round the 1024th root up strictly, even at exact powers. -/
def scale (n : ℕ) : ℕ := Nat.nthRoot 1024 n + 1

theorem scale_pos (n : ℕ) : 0 < scale n := Nat.succ_pos _

theorem card_lt_scale_pow (n : ℕ) : n < scale n ^ 1024 := by
  unfold scale
  exact Nat.lt_pow_nthRoot_add_one (by decide) n

theorem tendsto_scale_atTop : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [eventually_ge_atTop (B ^ 1024)] with n hn
  exact ((Nat.le_nthRoot_iff (by decide : 1024 ≠ 0)).2 hn).trans (Nat.le_succ _)

theorem tendsto_scale_cast_atTop : Tendsto (fun n => (scale n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_scale_atTop

/-- For a positive cardinality, rounding costs at most a factor of two in the root. -/
theorem scale_pow_le_mul_card {n : ℕ} (hn : 0 < n) : scale n ^ 1024 ≤ 2 ^ 1024 * n := by
  let k := Nat.nthRoot 1024 n
  have hk : 1 ≤ k := (Nat.le_nthRoot_iff (by decide : 1024 ≠ 0)).2 (by rw [one_pow]; exact hn)
  have hM : scale n ≤ 2 * k := by change k + 1 ≤ 2 * k; omega
  calc
    scale n ^ 1024 ≤ (2 * k) ^ 1024 := Nat.pow_le_pow_left hM _
    _ = 2 ^ 1024 * k ^ 1024 := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_nthRoot_le (.inl (by decide)))

/-- Any fixed positive slack in the exponent eventually absorbs the rounding
factor. In particular one may take `δ = 1/16` rather than `δ = 1`. -/
theorem eventually_scale_rpow_le_card {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (scale n : ℝ) ^ (1024 - δ) ≤ n := by
  have htop : Tendsto (fun n => (scale n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_scale_cast_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), htop.eventually_ge_atTop ((2 : ℝ) ^ 1024)]
    with n hn hδM
  have hup : (scale n : ℝ) ^ 1024 ≤ (2 : ℝ) ^ 1024 * n := by
    exact_mod_cast scale_pow_le_mul_card hn
  apply (mul_le_mul_iff_left₀ (show 0 < (2 : ℝ) ^ 1024 by positivity)).mp
  calc
    (scale n : ℝ) ^ (1024 - δ) * 2 ^ 1024 ≤ (scale n : ℝ) ^ (1024 - δ) * (scale n : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_left hδM (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (scale n : ℝ) ^ (1024 : ℕ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (scale_pos n)), sub_add_cancel, Real.rpow_ofNat]
    _ ≤ _ := hup.trans_eq (mul_comm _ _)

theorem eventually_scale_pow_le_card : ∀ᶠ n : ℕ in atTop, scale n ^ 1023 ≤ n := by
  filter_upwards [eventually_scale_rpow_le_card (δ := 1) zero_lt_one] with n hn
  rw [show (1024 : ℝ) - 1 = 1023 by norm_num, Real.rpow_ofNat] at hn
  exact_mod_cast hn

/-- The single integer lower bound already pays for the `M^2045` threshold:
`2045 + 1 = 2 * 1023`. -/
theorem pow2045_div_sq_le_one_div {M n : ℕ} (hn : M ^ 1023 ≤ n) :
    (M : ℝ) ^ 2045 / (n : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · norm_num
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlo : (M : ℝ) ^ 1023 ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := (pow_pos hM' _).trans_le hlo
  apply (div_le_div_iff₀ (pow_pos hn' 2) hM').2
  calc
    (M : ℝ) ^ 2045 * M = ((M : ℝ) ^ 1023) ^ 2 := by rw [← pow_succ, ← pow_mul]
    _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (pow_nonneg hM'.le _) hlo 2
    _ = _ := (one_mul _).symm

theorem tendsto_scale_error :
    Tendsto (fun n : ℕ => (scale n : ℝ) ^ 2045 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (eventually_scale_pow_le_card.mono fun _ hn => pow2045_div_sq_le_one_div hn)
    (tendsto_scale_cast_atTop.const_div_atTop 1)

/-- The maximum-degree cap and the strict lower bound for the spine options
hold at the same scale. -/
theorem eventually_scale_degree_bounds {D η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, D * Real.sqrt n < (scale n : ℝ) ^ 513 ∧
      (scale n : ℝ) ^ 509 < η * Real.sqrt n := by
  filter_upwards [eventually_scale_pow_le_card, eventually_gt_atTop (0 : ℕ),
    tendsto_scale_cast_atTop.eventually_gt_atTop D,
    tendsto_scale_cast_atTop.eventually_gt_atTop (1 / η)] with n hlo hn hD hηM
  have hM : 0 < (scale n : ℝ) := Nat.cast_pos.mpr (scale_pos n)
  have hs₁ : (scale n : ℝ) ^ 510 ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right (scale_pos n) (by decide : 510 * 2 ≤ 1023)).trans hlo
  have hs₂ : Real.sqrt n ≤ (scale n : ℝ) ^ 512 := by
    apply (Real.sqrt_le_left (pow_nonneg hM.le _)).2
    rw [← pow_mul]
    exact_mod_cast (card_lt_scale_pow n).le
  constructor
  · calc
      D * Real.sqrt n < (scale n : ℝ) * Real.sqrt n :=
        mul_lt_mul_of_pos_right hD (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn))
      _ ≤ (scale n : ℝ) * (scale n : ℝ) ^ 512 := mul_le_mul_of_nonneg_left hs₂ hM.le
      _ = _ := (pow_succ' _ 512).symm
  · calc
      (scale n : ℝ) ^ 509 = 1 * (scale n : ℝ) ^ 509 := (one_mul _).symm
      _ < (η * (scale n : ℝ)) * (scale n : ℝ) ^ 509 :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀' hη).mp hηM) (pow_pos hM _)
      _ = η * (scale n : ℝ) ^ 510 := by rw [mul_assoc, ← pow_succ']
      _ ≤ η * Real.sqrt n := mul_le_mul_of_nonneg_left hs₁ hη.le

/-- One scale works for every bound simultaneously, for **all** sufficiently
large cardinalities. Take `B = 1000000`, for example. No sign assumptions on
the upper-bound constants `D` and `C` are necessary. -/
theorem eventually_exists_scale {D C η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, B ≤ M ∧ n ≤ M ^ 1024 ∧ M ^ 1023 ≤ n ∧
      D * Real.sqrt n ≤ (M : ℝ) ^ 513 ∧ (M : ℝ) ^ 509 < η * Real.sqrt n ∧
      C ≤ (M : ℝ) ∧ (M : ℝ) ^ 2045 / (n : ℝ) ^ 2 ≤ ε := by
  filter_upwards [tendsto_scale_atTop.eventually_ge_atTop B, eventually_scale_pow_le_card,
    eventually_scale_degree_bounds (D := D) hη, tendsto_scale_cast_atTop.eventually_ge_atTop C,
    tendsto_scale_error.eventually_le_const hε] with n hB hn ⟨hΔ, hmin⟩ hC herr
  exact ⟨scale n, hB, (card_lt_scale_pow n).le, hn, hΔ.le, hmin, hC, herr⟩

/- Deletion budget. -/

/-- An energy bound with a fixed coefficient `K` saves four powers of `M` at
load cap `M^8`. Thus `n ≤ M^1024` gives at most `K * M^1020` discarded centers.
The hypothesis uses natural division, as in the finite selection estimate. -/
theorem discard_mul_fourth_le {M n K E d : ℕ} (hM : 0 < M) (hE : E ≤ K * M ^ 4 * n)
    (hd : d ≤ E / (M ^ 8 + 1)) : d * M ^ 4 ≤ K * n := by
  apply (mul_le_mul_iff_left₀ (pow_pos hM 4)).mp
  calc
    d * M ^ 4 * M ^ 4 = d * M ^ 8 := by rw [mul_assoc, ← pow_add]
    _ ≤ d * (M ^ 8 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ E := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp hd
    _ ≤ K * M ^ 4 * n := hE
    _ = K * n * M ^ 4 := by ac_rfl

/-- With congestion factor `U ≤ M^4`, absorbing a book size `b ≤ M` costs one
of the four powers saved above. For `n ≤ M^1024` the resulting count is at most
`2 * M^1021` centers. -/
theorem discard_mul_cube_le {M n U b d : ℕ} (hM : 0 < M) (hU : U ≤ M ^ 4) (hb : b ≤ M)
    (hd : d ≤ (U + 1) * b * n / (M ^ 8 + 1)) : d * M ^ 3 ≤ 2 * n := by
  have h₄ : 1 ≤ M ^ 4 := pow_pos hM _
  have hU' : U + 1 ≤ 2 * M ^ 4 := by omega
  have hE : (U + 1) * b * n ≤ (2 * b) * M ^ 4 * n := calc
    _ ≤ (2 * M ^ 4) * b * n := by gcongr
    _ = _ := by ac_rfl
  apply (mul_le_mul_iff_left₀ hM).mp
  calc
    d * M ^ 3 * M = d * M ^ 4 := by rw [mul_assoc, ← pow_succ]
    _ ≤ 2 * b * n := discard_mul_fourth_le hM hE hd
    _ ≤ 2 * M * n := by gcongr
    _ = 2 * n * M := by ac_rfl

/-- Charge each discarded center using the actual degree bound `Δ ≤ D * √n`,
not the rounded cap `M^513`. Thus a discard fraction at most `K/M^3` loses
at most `K * D^2 / M^3` of the `n^2` budget. -/
theorem discard_error_le {n M d Δ : ℕ} {K D : ℝ} (hn : 0 < n) (hM : 0 < M)
    (hd : (d : ℝ) * (M : ℝ) ^ 3 ≤ K * n) (hΔ : (Δ : ℝ) ≤ D * Real.sqrt n) :
    (d : ℝ) * (Δ : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ K * D ^ 2 / (M : ℝ) ^ 3 := by
  have hΔ₂ : (Δ : ℝ) ^ 2 ≤ D ^ 2 * n := by
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using
      pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ 2
  apply (div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 2) (pow_pos (Nat.cast_pos.mpr hM) 3)).2
  calc
    (d : ℝ) * (Δ : ℝ) ^ 2 * (M : ℝ) ^ 3 ≤ (d : ℝ) * (D ^ 2 * n) * (M : ℝ) ^ 3 := by gcongr
    _ = ((d : ℝ) * (M : ℝ) ^ 3) * (D ^ 2 * n) := by ring
    _ ≤ (K * n) * (D ^ 2 * n) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by ring

/-- Uniform vanishing of the normalized deletion loss: `d` and `Δ` may both
depend on `n`. Apply `discard_mul_cube_le` to take `K = 2` for the finite cap. -/
theorem eventually_discard_error_le {K D ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d Δ : ℕ, (d : ℝ) * (scale n : ℝ) ^ 3 ≤ K * n →
      (Δ : ℝ) ≤ D * Real.sqrt n → (d : ℝ) * (Δ : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ ε := by
  have htop : Tendsto (fun n => (scale n : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_scale_cast_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (htop.const_div_atTop (K * D ^ 2)).eventually_le_const hε] with n hn herr d Δ hd hΔ
  exact (discard_error_le hn (scale_pos n) hd hΔ).trans herr

end Route713
