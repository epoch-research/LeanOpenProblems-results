import FormalConjecturesUtil

/-!
# Elementary finite reciprocal-sum bounds

These are finite-sum groundwork lemmas. All summation intervals have the form
`Finset.Ioc`, and subtraction in a natural-number denominator is performed
before casting to `ℝ`.
-/

open scoped BigOperators

namespace Erdos1057.Auxiliary

/-- The summand in the telescoping estimate, with natural subtraction made explicit. -/
lemma one_div_mul_pred_eq_sub (k : ℕ) (hk : 2 ≤ k) :
    1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) =
      1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  field_simp [ne_of_gt (by linarith : (0 : ℝ) < k), ne_of_gt (sub_pos.mpr hk')]
  ring

/-- Exact telescoping on `(B, N]` when `1 ≤ B ≤ N`. -/
theorem sum_Ioc_one_div_mul_pred_eq (B N : ℕ) (hB : 1 ≤ B) (hBN : B ≤ N) :
    (∑ k ∈ Finset.Ioc B N, 1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) =
      1 / (B : ℝ) - 1 / (N : ℝ) := by
  induction N, hBN using Nat.le_induction with
  | base => simp
  | succ N hBN ih =>
      rw [Finset.sum_Ioc_succ_top hBN, ih,
        one_div_mul_pred_eq_sub (N + 1) (by omega)]
      simp

/-- The reciprocal-product sum is at most `1 / B`, including empty intervals. -/
theorem sum_Ioc_one_div_mul_pred_le (B N : ℕ) (hB : 1 ≤ B) :
    (∑ k ∈ Finset.Ioc B N, 1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) ≤
      1 / (B : ℝ) := by
  by_cases hBN : B ≤ N
  · rw [sum_Ioc_one_div_mul_pred_eq B N hB hBN]
    exact sub_le_self _ (by positivity)
  · rw [Finset.Ioc_eq_empty_of_le (by omega : N ≤ B), Finset.sum_empty]
    positivity

/-- Compare each reciprocal square with the preceding reciprocal product. -/
theorem sum_Ioc_one_div_sq_le (A N : ℕ) (hA : 1 ≤ A) :
    (∑ k ∈ Finset.Ioc A N, 1 / (k : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  calc
    (∑ k ∈ Finset.Ioc A N, 1 / (k : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.Ioc A N, 1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hAk : A < k := (Finset.mem_Ioc.mp hk).1
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hpredpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k - 1 by omega)
      apply one_div_le_one_div_of_le (mul_pos hkpos hpredpos)
      calc
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) * k :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le k 1) (by positivity)
        _ = (k : ℝ) ^ 2 := (pow_two _).symm
    _ ≤ 1 / (A : ℝ) := sum_Ioc_one_div_mul_pred_le A N hA

/-- A coarse real-valued cardinality bound, valid even when `A` or `B` is zero. -/
theorem card_Ioc_mul_le (A B : ℕ) :
    ((Finset.Ioc A (A * B)).card : ℝ) ≤ (A : ℝ) * (B : ℝ) := by
  rw [Nat.card_Ioc]
  exact_mod_cast Nat.sub_le (A * B) A

/-- A nonnegative constant summed over `(A, A * B]` has at most `A * B` terms. -/
theorem sum_Ioc_mul_const_le (A B : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ _k ∈ Finset.Ioc A (A * B), c) ≤ (A : ℝ) * (B : ℝ) * c := by
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_Ioc_mul_le A B) hc

end Erdos1057.Auxiliary
