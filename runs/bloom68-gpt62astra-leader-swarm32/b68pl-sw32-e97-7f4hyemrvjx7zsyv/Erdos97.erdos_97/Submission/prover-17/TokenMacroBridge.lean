import Submission.Macro30
import Submission.TokenLabels
import Submission.TokenProduct

/-! Macro layer of the multiplicative token construction.  Counting fibers leaves one
surplus prefix, so all normalized base points lie at the three corners. -/

open Complex TokenMacro TokenLabels
open scoped BigOperators

noncomputable section
namespace TokenMacroBridge

/-- The common multiplier of the three macro corners. -/
def C (k : ℝ) : ℂ := ∏ c : Color, (corner k c)^3

/-- The unperturbed physical site. -/
def B (k : ℝ) (x : Label) : ℂ := TokenProduct.eval (assign x) (fun _ => ratio k)

theorem ratio_prod (k : ℝ) : ∏ c : Color, ratio k c = 1 := by
  norm_num [Fin.prod_univ_succ, ratio, low]; field_simp

theorem prefix_eq (k : ℝ) (c : Color) : (∏ l ∈ Finset.Iio c, ratio k l) = corner k c := by
  have h (z : Color) : Finset.Iio z = Finset.univ.filter (fun l => l < z) := by ext; simp
  rw [h, Finset.prod_filter]
  fin_cases c <;> norm_num [Fin.prod_univ_succ, Fin.lt_def, ratio, corner, low] <;> field_simp

@[simp] theorem C_ne (k : ℝ) : C k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro c _
  exact pow_ne_zero _ (corner_ne _ _)

theorem B_eq (k : ℝ) (x : Label) : B k x = C k * corner k (act x) := by
  rw [B, TokenProduct.eval_base_active (assign x) _ (act x) 3 (card_fiber x)]
  simp only [prefix_eq, C]

@[simp] theorem B_ne (k : ℝ) (x : Label) : B k x ≠ 0 := by
  rw [B_eq]; exact mul_ne_zero (C_ne _) (corner_ne _ _)

theorem div_B (k : ℝ) (x y : Label) : B k y / B k x = corner k (act y) / corner k (act x) := by
  rw [B_eq, B_eq, mul_div_mul_left _ _ (C_ne _)]

private theorem normSupport {n u v : ℂ} (hn : n ≠ 0) (hu : u ≠ 0)
    (h : ((starRingEnd ℂ) (n * u) * (v - u)).re < 0) : ((v/u - 1)/n).re < 0 := by
  have hn' : 0 < normSq (n * u) := normSq_pos.mpr (mul_ne_zero hn hu)
  let den := n*u
  have hdiv : (v/u-1)/n = (v-u)/den := by dsimp [den]; field_simp
  rw [hdiv, div_eq_mul_inv, Complex.inv_def]
  rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_comm] at h
  exact mul_neg_of_neg_of_pos h (inv_pos.mpr hn')

/-- Cross tests in the rational chart. -/
theorem cross_rat {k : ℝ} (hk : 0 < k) (hk' : k < 1) (x y : Label) (h : B k y ≠ B k x) :
    ((B k y / B k x - 1)/(normal k)).re < 0 := by
  rw [div_B]
  apply normSupport (normal_ne k) (corner_ne _ _)
  apply support_of_ne hk hk'
  exact fun he => h (by rw [B_eq, B_eq, he])

/-- The same strict support tests in the logarithmic chart. -/
theorem cross_log {k : ℝ} (hk : 0 < k) (hk' : k < 1) (x y : Label) (h : B k y ≠ B k x) :
    ((1 + (slope k : ℂ)*I) * (B k y / B k x)).re < 1 := by
  have h' := cross_rat hk hk' x y h
  let z := B k y / B k x
  change ((z - 1)/(normal k)).re < 0 at h'
  change ((1+(slope k:ℂ)*I)*z).re < 1
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at h'
  have h'' := neg_of_mul_neg_left h' (inv_pos.mpr (normSq_pos.mpr (normal_ne k))).le
  simp [normal, Complex.mul_re, Complex.mul_im] at h'' ⊢
  rw [mul_comm (slope k)]
  linarith

end TokenMacroBridge
