import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.Window

open Filter Real
open scoped Topology

private theorem poly_window_decay (d : ℕ) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) ^ d *
      (2 * (10 * ((r : ℝ) + 3) * sqrt ((2 : ℝ) ^ (r+2))) + 1) / (2 : ℝ) ^ r)
      atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (d+1) Real.one_lt_sqrt_two
  have g := tendsto_pow_const_div_const_pow_of_one_lt d Real.one_lt_sqrt_two
  have f := tendsto_pow_const_div_const_pow_of_one_lt d (r := 2) (by norm_num)
  have ht := ((h.const_mul 40).add (g.const_mul 120)).add f
  simp only [mul_zero, add_zero] at ht
  refine ht.congr (fun r ↦ ?_)
  have hsq : (sqrt 2 ^ r) ^ 2 = (2 : ℝ) ^ r := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hs : sqrt ((2 : ℝ) ^ (r+2)) = 2 * (sqrt 2 ^ r) := by
    rw [pow_add, ← hsq, ← Real.sqrt_sq (show 0 ≤ 2 * sqrt 2 ^ r by positivity)]
    congr 1; ring
  rw [hs, pow_succ]
  rw [← hsq]
  field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2))]; ring

/-- All fixed polynomial losses in the label exponent are allowed in the sign-window error. -/
theorem tendsto_window_error_of_le_pow {α : Type*} {l : Filter α}
    (r : α → ℕ) (w : α → ℝ) (d : ℕ) (hr : Tendsto r l atTop)
    (hw₀ : ∀ᶠ n in l, 0 ≤ w n) (hw : ∀ᶠ n in l, w n ≤ (r n : ℝ)^d) :
    Tendsto (fun n ↦ w n * (2 * (10 * ((r n : ℝ) + 3) *
      sqrt ((2 : ℝ) ^ (r n + 2))) + 1) / (2 : ℝ) ^ r n) l (𝓝 0) := by
  apply squeeze_zero' (g := fun n ↦ (r n : ℝ)^d * (2 * (10 * ((r n : ℝ) + 3) *
      sqrt ((2 : ℝ) ^ (r n + 2))) + 1) / (2 : ℝ) ^ r n)
  · filter_upwards [hw₀] with n hn; positivity
  · filter_upwards [hw] with n hn; gcongr
  · exact (poly_window_decay d).comp hr

/-- Exponential overhead in the field count `k` is harmless whenever `2 ^ k ≤ r`
eventually, for *any* fixed multiplier `C` in the exponent. -/
theorem tendsto_window_error {α : Type*} {l : Filter α} (k r : α → ℕ) (C : ℕ)
    (hr : Tendsto r l atTop) (hk : ∀ᶠ n in l, 2 ^ k n ≤ r n) :
    Tendsto (fun n ↦ (2 : ℝ) ^ (C * k n) *
      (2 * (10 * ((r n : ℝ) + 3) * sqrt ((2 : ℝ) ^ (r n + 2))) + 1) /
        (2 : ℝ) ^ r n) l (𝓝 0) := by
  apply tendsto_window_error_of_le_pow r _ C hr (Eventually.of_forall (fun n ↦ by positivity))
  filter_upwards [hk] with n hn
  rw [Nat.mul_comm, pow_mul]
  gcongr; exact_mod_cast hn

end Erdos66.Window
