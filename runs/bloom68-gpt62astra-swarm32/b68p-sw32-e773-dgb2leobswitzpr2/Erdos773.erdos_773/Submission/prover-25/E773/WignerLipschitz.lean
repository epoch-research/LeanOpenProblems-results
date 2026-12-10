import Submission.E773.Defs

/-! # Uniform bounds for a Wigner slice

The normalized Wigner slice `W N f h` has supremum norm at most `1` and
Lipschitz constant at most `2 * Real.pi * N` if `f` is supported in `box N`
and `l2sq N f ≤ 1`. The proofs also apply when `N = 0`.
-/

namespace E773

noncomputable section

open scoped BigOperators

/-- Descend the real exponential chord bound to the quotient norm on `T`. -/
private lemma e_sub_one_le (t : T) : ‖e t - 1‖ ≤ 2 * Real.pi * ‖t‖ := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [mul_comm (2 * Real.pi), ← div_le_iff₀ hp, QuotientAddGroup.le_norm_iff]
  rintro r rfl
  rw [div_le_iff₀ hp, mul_comm ‖r‖]
  change ‖(AddCircle.toCircle (r : T) : ℂ) - 1‖ ≤ _
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm _ Complex.I]
  calc
    _ ≤ ‖(2 * Real.pi) * r‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [norm_mul, Real.norm_of_nonneg hp.le]

private lemma e_sub_le (x y : T) : ‖e x - e y‖ ≤ 2 * Real.pi * ‖x - y‖ := by
  have hm : e (x - y) * e y = e x := by
    rw [e, e, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
    rfl
  calc
    ‖e x - e y‖ = ‖(e (x - y) - 1) * e y‖ := by rw [sub_mul, one_mul, hm]
    _ = ‖e (x - y) - 1‖ := by rw [norm_mul, show ‖e y‖ = 1 from Circle.norm_coe _, mul_one]
    _ ≤ _ := e_sub_one_le _

private lemma e_box_sub_le {N : ℕ} {n : ℤ} (hn : n ∈ box N) (x y : T) :
    ‖e ((-n) • x) - e ((-n) • y)‖ ≤ 2 * Real.pi * N * ‖x - y‖ := by
  have hn' : |n| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
  have hnR : ‖n‖ ≤ (N : ℝ) := by rw [Int.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast hn'
  calc
    _ ≤ 2 * Real.pi * ‖(-n) • (x - y)‖ := by
      simpa only [smul_sub] using e_sub_le ((-n) • x) ((-n) • y)
    _ ≤ 2 * Real.pi * (‖-n‖ * ‖x - y‖) := by gcongr; exact norm_zsmul_le ..
    _ ≤ _ := by rw [norm_neg, ← mul_assoc]; gcongr

/-- The translated square sum cannot gain mass outside the support of `f`. -/
private lemma sum_sq_shift_le {N : ℕ} {f : RF} (hs : supp (box N) f) (h : ℤ) :
    ∑ n ∈ box N, f (n + h) ^ 2 ≤ ∑ n ∈ box N, f n ^ 2 := by
  let s := (box N).image (fun n => n + h)
  calc
    ∑ n ∈ box N, f (n + h) ^ 2 = ∑ k ∈ s, f k ^ 2 := by
      dsimp [s]
      rw [Finset.sum_image (fun i _ j _ hij => add_right_cancel hij)]
    _ ≤ ∑ k ∈ s ∪ box N, f k ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
    _ = ∑ k ∈ box N, f k ^ 2 := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro k _ hk
      simp [hs k hk]

private lemma sum_abs_coeff_le {N : ℕ} {f : RF} (hs : supp (box N) f) (h : ℤ) :
    ∑ n ∈ box N, |f (n + h) * f n| ≤ ∑ n ∈ box N, f n ^ 2 := by
  have htwo : 2 * (∑ n ∈ box N, |f (n + h) * f n|) ≤
      (∑ n ∈ box N, f (n + h) ^ 2) + ∑ n ∈ box N, f n ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    simpa [abs_mul, ← mul_assoc] using two_mul_le_add_sq |f (n + h)| |f n|
  linarith [sum_sq_shift_le hs h]

/-- Pair the Wigner coefficients with any multiplier bounded by `C` on the box. -/
private lemma sum_test_bound {N : ℕ} {f : RF} (hs : supp (box N) f) (h : ℤ)
    (g : ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ n ∈ box N, ‖g n‖ ≤ C) :
    ‖(∑ n ∈ box N, (f (n + h) * f n : ℝ) * g n) / (N : ℂ)‖ ≤ l2sq N f * C := by
  rw [norm_div, Complex.norm_natCast, l2sq, mean, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ n ∈ box N, ‖((f (n + h) * f n : ℝ) : ℂ) * g n‖ := norm_sum_le ..
    _ ≤ ∑ n ∈ box N, |f (n + h) * f n| * C := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hg n hn) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_abs_coeff_le hs h) hC

/-- A Wigner slice of a normalized input has pointwise norm at most `1`. -/
theorem W_norm_le_one {N : ℕ} {f : RF} (hs : supp (box N) f) (hf : l2sq N f ≤ 1)
    (h : ℤ) (x : T) : ‖W N f h x‖ ≤ 1 := by
  calc
    _ ≤ l2sq N f * 1 := sum_test_bound hs h (fun n => e ((-n) • x)) zero_le_one
      (fun n _ => (Circle.norm_coe _).le)
    _ ≤ 1 := by simpa using hf

/-- A Wigner slice is Lipschitz in its torus argument, uniformly in the time shift. -/
theorem W_lipschitz {N : ℕ} {f : RF} (hs : supp (box N) f) (hf : l2sq N f ≤ 1)
    (h : ℤ) (x y : T) : ‖W N f h x - W N f h y‖ ≤ 2 * Real.pi * N * ‖x - y‖ := by
  let C : ℝ := 2 * Real.pi * N * ‖x - y‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ = ‖(∑ n ∈ box N, (f (n + h) * f n : ℝ) * (e ((-n) • x) - e ((-n) • y))) / (N : ℂ)‖ := by
      unfold W
      rw [← sub_div, ← Finset.sum_sub_distrib]
      simp only [mul_sub]
    _ ≤ l2sq N f * C := sum_test_bound hs h _ hC (fun _ hn => e_box_sub_le hn x y)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hf hC

end
end E773
