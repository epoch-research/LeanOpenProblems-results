import FormalConjecturesUtil

/-!
# Analytic estimates for almost-regularization

The scale used for regularization exists because `p ^ (r - 1)` is unbounded when
`1 < r`. The remaining lemmas are elementary estimates for sparse or tiny graphs.
-/

namespace Erdos571.Regularization

/-- Choose a natural regularization scale whose incidence-loss factor is at most `1 / 4`. -/
theorem exists_regularization_scale (r : ℝ) (hr : 1 < r) :
    ∃ p : ℕ, 2 ≤ p ∧ (p : ℝ) * (4 / (p : ℝ)) ^ r ≤ 1 / 4 := by
  have ht : Filter.Tendsto (fun p : ℕ => (p : ℝ) ^ (r - 1))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
  obtain ⟨p, hpow, hp⟩ :=
    ((ht.eventually (Filter.eventually_ge_atTop ((4 : ℝ) ^ (r + 1)))).and
      (Filter.eventually_ge_atTop 2)).exists
  refine ⟨p, hp, ?_⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hp)
  have hpow' : (4 : ℝ) ^ r * 4 ≤ (p : ℝ) ^ r / p := by
    simpa only [Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      Real.rpow_sub hp', Real.rpow_one] using hpow
  have hmul := (le_div_iff₀ hp').mp hpow'
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4) hp'.le, ← mul_div_assoc]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hp' r)).mpr
  nlinarith

namespace Analytic

/-- A positive natural number is bounded by its real power with exponent at least one. -/
lemma natCast_le_rpow (r : ℝ) (hr : 1 ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ≤ (n : ℝ) ^ r := by
  exact Real.self_le_rpow_of_one_le (by exact_mod_cast hn) hr

/-- Quotient of a square by a real power. No restriction on the exponent is needed. -/
lemma natCast_sq_div_rpow (n : ℕ) (hn : 0 < n) (r : ℝ) :
    (n : ℝ) ^ 2 / (n : ℝ) ^ r = (n : ℝ) ^ (2 - r) := by
  rw [Real.rpow_sub (by exact_mod_cast hn : (0 : ℝ) < n), Real.rpow_two]

end Analytic

end Erdos571.Regularization

