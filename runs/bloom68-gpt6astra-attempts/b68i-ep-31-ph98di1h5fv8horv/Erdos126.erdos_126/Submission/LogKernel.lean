import Submission.Kernel

/-!
# Conditional negative semidefiniteness of the logarithmic sum kernel

The change of variables `r i = (a i - 1) / (a i + 1)` reduces the logarithm
of a sum to `log (1 - r i * r j)`, up to constant and single-index terms.
The power series for the negative of this last kernel has nonnegative
quadratic forms, since each coefficient is a square.
-/

namespace SumPrime

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

private theorem log_one_sub_mul_quad_nonpos (r : ι → ℝ)
    (hr : ∀ i, |r i| < 1) (x : ι → ℝ) :
    quad (fun i j => Real.log (1 - r i * r j)) x ≤ 0 := by
  classical
  have hpair (i j : ι) : |r i * r j| < 1 := by
    rw [abs_mul]
    calc
      |r i| * |r j| ≤ |r i| * 1 :=
        mul_le_mul_of_nonneg_left (hr j).le (abs_nonneg _)
      _ < 1 := by simpa using hr i
  have hs : HasSum
      (fun k : ℕ => ∑ i, ∑ j,
        x i * x j * ((r i * r j) ^ (k + 1) / ((k : ℝ) + 1)))
      (∑ i, ∑ j, x i * x j * (-Real.log (1 - r i * r j))) := by
    apply hasSum_sum
    intro i hi
    apply hasSum_sum
    intro j hj
    exact (Real.hasSum_pow_div_log_of_abs_lt_one (hpair i j)).mul_left (x i * x j)
  have hterm (k : ℕ) :
      (∑ i, ∑ j, x i * x j * ((r i * r j) ^ (k + 1) / ((k : ℝ) + 1))) =
        (∑ i, x i * r i ^ (k + 1)) ^ 2 / ((k : ℝ) + 1) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_div, mul_pow]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hnonneg : 0 ≤ ∑ i, ∑ j, x i * x j * (-Real.log (1 - r i * r j)) := by
    apply hasSum_le _ hasSum_zero hs
    intro k
    rw [hterm]
    exact div_nonneg (sq_nonneg _) (by positivity)
  simpa only [mul_neg, Finset.sum_neg_distrib, neg_nonneg, quad] using hnonneg

/-- The logarithm of the pairwise-sum kernel is conditionally negative
semidefinite whenever all entries are at least one. No distinctness assumption
on the entries is needed. -/
theorem log_add_cnd (a : ι → ℝ) (ha : ∀ i, 1 ≤ a i) :
    CND (fun i j => Real.log (a i + a j)) := by
  classical
  let r : ι → ℝ := fun i => (a i - 1) / (a i + 1)
  have hden (i : ι) : 0 < a i + 1 := by linarith [ha i]
  have hr0 (i : ι) : 0 ≤ r i :=
    div_nonneg (sub_nonneg.mpr (ha i)) (hden i).le
  have hr1 (i : ι) : r i < 1 := by
    dsimp [r]
    apply (div_lt_one (hden i)).mpr
    linarith
  have hprod (i j : ι) : r i * r j < 1 := by
    calc
      r i * r j ≤ r i * 1 := mul_le_mul_of_nonneg_left (hr1 j).le (hr0 i)
      _ < 1 := by simpa using hr1 i
  have hsub (i : ι) : 1 - r i ≠ 0 := ne_of_gt (sub_pos.mpr (hr1 i))
  have hsubprod (i j : ι) : 1 - r i * r j ≠ 0 :=
    ne_of_gt (sub_pos.mpr (hprod i j))
  have hsum (i j : ι) :
      a i + a j = 2 * (1 - r i * r j) / ((1 - r i) * (1 - r j)) := by
    apply (eq_div_iff (mul_ne_zero (hsub i) (hsub j))).mpr
    dsimp [r]
    field_simp [ne_of_gt (hden i), ne_of_gt (hden j)]
    ring
  have hlog (i j : ι) :
      Real.log (a i + a j) = Real.log 2 + Real.log (1 - r i * r j)
        - Real.log (1 - r i) - Real.log (1 - r j) := by
    rw [hsum i j,
      Real.log_div (mul_ne_zero (by norm_num) (hsubprod i j))
        (mul_ne_zero (hsub i) (hsub j)),
      Real.log_mul (by norm_num) (hsubprod i j),
      Real.log_mul (hsub i) (hsub j)]
    ring
  intro x hx
  have hleft (c : ι → ℝ) : (∑ i, ∑ j, x i * x j * c i) = 0 := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hx, mul_zero, zero_mul]
    simp
  have hright (c : ι → ℝ) : (∑ i, ∑ j, x i * x j * c j) = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hx, zero_mul]
  have hquad : quad (fun i j => Real.log (a i + a j)) x =
      quad (fun i j => Real.log (1 - r i * r j)) x := by
    unfold quad
    simp_rw [hlog, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hleft (fun _ => Real.log 2), hleft (fun i => Real.log (1 - r i)),
      hright (fun i => Real.log (1 - r i))]
    ring
  rw [hquad]
  exact log_one_sub_mul_quad_nonpos r
    (fun i => by simpa only [abs_of_nonneg (hr0 i)] using hr1 i) x

end SumPrime
