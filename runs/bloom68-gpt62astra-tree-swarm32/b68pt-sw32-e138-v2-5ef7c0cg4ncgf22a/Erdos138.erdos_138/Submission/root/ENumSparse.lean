import FormalConjecturesUtil

/-! Dyadic tail estimates for independent sparse bits. -/

namespace Erdos138.Sparse

lemma one_sub_pow_le_dyadic (l : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1-x)^l ≤ (2:ℝ)^(-x*(l:ℝ)) := by
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
  have hsingle : 1-x ≤ (2:ℝ)^(-x) := calc
    1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    _ ≤ 2^(-x) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hlog hx0]
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hx1) hsingle l

lemma miss_tail_dyadic {q : ℝ} (l : ℕ) (hq : 1 ≤ q) :
    (1-1/q)^l ≤ (2:ℝ)^(-(l:ℝ)/q) := by
  have h := one_sub_pow_le_dyadic l (show 0 ≤ (1:ℝ)/q by positivity)
    ((div_le_one (by linarith)).mpr hq)
  convert h using 2; ring

lemma mul_dyadic_le {a s t u : ℝ} (ha : a ≤ 2^s) (hst : s+t ≤ u) :
    a*2^t ≤ 2^u := calc
  a*2^t ≤ 2^s*2^t := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (by norm_num) _)
  _ ≤ 2^u := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hst

lemma bias_tail_dyadic {q t : ℝ} (l : ℕ) (hq : 2 ≤ q) (ht : t ≤ (l:ℝ)/(8*q)) :
    (2:ℝ)^t * (1-1/(2*q))^l ≤ (2:ℝ)^(-(l:ℝ)/(4*q)) := by
  rw [mul_comm]
  apply mul_dyadic_le (miss_tail_dyadic l (show 1 ≤ 2*q by linarith))
  have hq' : 0 < q := by linarith
  calc -(l:ℝ)/(2*q) + t ≤ -(l:ℝ)/(2*q) + (l:ℝ)/(8*q) := by gcongr
       _ ≤ _ := by field_simp; linarith

lemma union_dyadic_half {a s r : ℝ} (ha : a ≤ 2^s) (hr : s+1 ≤ r) :
    a*2^(-r) ≤ 1/2 := by
  have h := mul_dyadic_le ha (show s + -r ≤ -1 by linarith)
  simpa [Real.rpow_neg_one] using h

lemma union_dyadic_half_log {M : ℕ} {r : ℝ} (hM : Real.log (M:ℝ) ≤ (r-1)*Real.log 2) :
    (M:ℝ)*2^(-r) ≤ 1/2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · norm_num
  · apply union_dyadic_half (s := r-1) _ (by linarith)
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp (by rwa [mul_comm] at hM)

end Erdos138.Sparse
