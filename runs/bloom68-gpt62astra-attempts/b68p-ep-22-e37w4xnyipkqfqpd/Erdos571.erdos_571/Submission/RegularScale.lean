import Submission.RegularBase

/-! Choice of partition scale in terms of the exponent. -/
namespace E571.Regular

/-- With `t` sufficiently large, even all `t` tests on `3n/t` vertices cost at most
half of the allowed edge mass. -/
lemma choose_scale {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ t : ℕ, 4 ≤ t ∧ ∀ n : ℝ, 0 ≤ n →
      (t : ℝ) * (3*n/t) ^ (1+β) ≤ n ^ (1+β) / 2 := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((18:ℝ) ^ β⁻¹)
  let t := k+4
  have ht : 4 ≤ t := by dsimp [t]; omega
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hpow : (18:ℝ) ≤ (t:ℝ)^β := by
    apply (Real.rpow_inv_le_iff_of_pos (by norm_num) ht'.le hβ).mp
    exact hk.trans (by exact_mod_cast (show k ≤ t by omega))
  have h3 : (3:ℝ) ^ (1+β) ≤ 9 := by
    calc (3:ℝ) ^ (1+β) ≤ (3:ℝ) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = _ := by norm_num
  refine ⟨t, ht, fun n hn => ?_⟩
  rw [Real.div_rpow (by positivity) ht'.le, Real.mul_rpow (by norm_num) hn,
    Real.rpow_add ht', Real.rpow_one, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  calc (t:ℝ) * ((3:ℝ)^(1+β) * n^(1+β)) ≤ t * (9 * n^(1+β)) := by gcongr
       _ ≤ n^(1+β)/2 * (t * (t:ℝ)^β) := by
         nlinarith only [mul_nonneg (mul_nonneg ht'.le (Real.rpow_nonneg hn (1+β))) (sub_nonneg.mpr hpow)]

end E571.Regular
