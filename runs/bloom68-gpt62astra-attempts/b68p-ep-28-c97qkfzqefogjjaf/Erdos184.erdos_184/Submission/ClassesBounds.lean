import Submission.Basic

/-! # Scalar bounds for geometric extraction

These lemmas depend on numbers only; in particular none of the eventual
thresholds depends on the vertex type or on a family of subsets.
-/

namespace EG.Classes

open Filter

/-- Any fixed coefficient is absorbed by a strictly larger exponent. -/
theorem eventually_mul_rpow_le (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop c)
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    _ ≤ (n : ℝ) ^ (b-a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [← Real.rpow_add hp, sub_add_cancel]

/-- Crude rounding bound for positive power scales. -/
theorem ceil_rpow_le_twice {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    (⌈(n : ℝ)^a⌉₊ : ℝ) ≤ 2*(n : ℝ)^a := by
  have h := Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) ha
  linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) a)]

/-- `c log n < n^a` eventually, with the threshold independent of all combinatorial data. -/
private theorem eventually_mul_log_lt (c a : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, c * Real.log n < (n : ℝ) ^ a := by
  have h := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop ha).bound (show 0 < (2*c)⁻¹ by positivity))
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp := Real.rpow_pos_of_pos (by linarith : 0 < (n : ℝ)) a
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn'), abs_of_pos hp] at hn
  have hmul := mul_le_mul_of_nonneg_left hn hc.le
  calc
    _ ≤ c * ((2*c)⁻¹ * (n : ℝ) ^ a) := hmul
    _ = (n : ℝ)^a / 2 := by field_simp
    _ < _ := by linarith

/-- Starting with at most `n^p` objects, removing a fraction `n^(-a)/2`
per step suffices for complete exhaustion within `⌊n^b⌋` steps if `b>a`. -/
theorem eventually_geometric_cutoff {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^p * (1 - (n : ℝ)^(-a)/2)^⌊(n : ℝ)^b⌋₊ < 1 := by
  have hlarge := ((tendsto_rpow_atTop (ha.trans_lt hab)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 1, hlarge,
    eventually_mul_log_lt (4*p) (b-a) (by positivity) (sub_pos.mpr hab)] with n hn hbig hlog
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  let f := (n : ℝ)^(-a)/2
  let k := ⌊(n : ℝ)^b⌋₊
  have hf : 0 ≤ 1-f := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr ha)
    dsimp [f]; linarith
  have hfloor : (n : ℝ)^b / 2 ≤ (k : ℝ) := by
    change 2 ≤ (n : ℝ)^b at hbig
    dsimp only [k]
    linarith [Nat.lt_floor_add_one ((n : ℝ)^b)]
  have hprod : (n : ℝ)^(b-a)/4 ≤ (k : ℝ)*f := by
    rw [sub_eq_add_neg, Real.rpow_add hn']
    dsimp only [f]
    calc
      _ = ((n : ℝ)^b/2) * ((n : ℝ)^(-a)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfloor (by positivity)
  calc
    _ ≤ (n : ℝ)^p * Real.exp (-f)^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hf (Real.one_sub_le_exp_neg _) _) (Real.rpow_nonneg hn'.le _)
    _ = Real.exp (Real.log n * p + (k : ℝ)*(-f)) := by
      rw [Real.rpow_def_of_pos hn', ← Real.exp_nat_mul, ← Real.exp_add]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith only [hlog, hprod])
    _ = 1 := Real.exp_zero

end EG.Classes
