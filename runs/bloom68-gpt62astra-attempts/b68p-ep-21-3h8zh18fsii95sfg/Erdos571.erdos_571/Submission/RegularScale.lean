import Submission.Words

/-! Numerical scale for the density increment. -/
namespace TurEx.Regular

/-- At this scale, even `k` sets of size `3*n/k` have at most a quarter of
one set of size `n` in the power `1+x`. -/
lemma exists_scale (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℝ, 0 ≤ n →
      (k : ℝ) * (3*n/k)^(1+x) ≤ n^(1+x)/4 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((36 : ℝ) ^ x⁻¹)
  have hk' : 0 < (k : ℝ) := lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hk
  have hpow : (36 : ℝ) ≤ (k : ℝ)^x :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) hk'.le hx).mp hk.le
  have h3 : (3 : ℝ)^(1+x) ≤ 9 := calc
    (3 : ℝ)^(1+x) ≤ (3 : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 9 := by norm_num [Real.rpow_two]
  refine ⟨k, by exact_mod_cast hk', ?_⟩
  intro n hn
  have hpos := Real.rpow_pos_of_pos hk' x
  have hratio : (3 : ℝ)^(1+x) / (k : ℝ)^x ≤ 1/4 := (div_le_iff₀ hpos).mpr (by linarith)
  calc (k : ℝ) * (3*n/k)^(1+x) = ((3 : ℝ)^(1+x) / (k : ℝ)^x) * n^(1+x) := by
         rw [Real.div_rpow (by positivity) hk'.le, Real.mul_rpow (by norm_num) hn,
           Real.rpow_add hk', Real.rpow_one]
         field_simp
       _ ≤ (1/4) * n^(1+x) := mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hn _)
       _ = n^(1+x)/4 := by ring

end TurEx.Regular
