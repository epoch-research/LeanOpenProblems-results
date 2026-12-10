import Submission.Stages

/-! # Linear budget for sparse groups

The palettes repeated for every ordered pair of classes cost at most
`7*n`: the sum of their exponents is `2*.02 + .79 = .83`. Full chunks
cost at most another `n`, since `1.56 ≤ 1 + .65`.
-/

namespace EG.Route.SparseGroups

theorem budgets {n q m : ℕ} (hn : 1 ≤ n) (hq : (q : ℝ) ≤ (n : ℝ)^(0.02 : ℝ))
    (hm : (m : ℝ) ≤ (n : ℝ)^(1.56 : ℝ)) :
    0 < scale n 0.65 ∧ q^2 * (3*scale n 0.79 + 1) ≤ 7*n ∧ m ≤ n*scale n 0.65 := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have mono {a b : ℝ} (hab : a ≤ b) := Real.rpow_le_rpow_of_exponent_le hn1 hab
  have hq2 : (q : ℝ)^2 ≤ (n : ℝ)^(0.04 : ℝ) := calc
    _ ≤ ((n : ℝ)^(0.02 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2
    _ = _ := by rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hd : 3*(scale n 0.79 : ℝ) + 1 ≤ 7*(n : ℝ)^(0.79 : ℝ) := by
    linarith only [Classes.ceil_rpow_le_twice hn (show (0 : ℝ) ≤ 0.79 by norm_num),
      Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 0.79 by norm_num)]
  refine ⟨Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hp _), ?_, ?_⟩
  · have h : (q : ℝ)^2 * (3*(scale n 0.79 : ℝ) + 1) ≤ 7*(n : ℝ) := calc
      _ ≤ (n : ℝ)^(0.04 : ℝ) * (7*(n : ℝ)^(0.79 : ℝ)) := mul_le_mul hq2 hd (by positivity) (by positivity)
      _ = 7*(n : ℝ)^(0.83 : ℝ) := by rw [mul_left_comm, ← Real.rpow_add hp]; norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [Real.rpow_one] using mono (show (0.83 : ℝ) ≤ 1 by norm_num)
    exact_mod_cast h
  · have h : (m : ℝ) ≤ (n : ℝ)*(scale n 0.65 : ℝ) := calc
      _ ≤ (n : ℝ)^(1.56 : ℝ) := hm
      _ ≤ (n : ℝ)^(1 + 0.65 : ℝ) := mono (by norm_num)
      _ = (n : ℝ)*(n : ℝ)^(0.65 : ℝ) := by rw [Real.rpow_add hp, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hp.le
    exact_mod_cast h

end EG.Route.SparseGroups
