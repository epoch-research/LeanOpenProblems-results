import Submission.PadicClique
import Submission.ExtremalBounds

/-!
# Superlogarithmic growth of the extremal prime support

The quadratic cardinality bound implies a square-root lower bound on the
extremal function, which grows faster than the logarithm.
-/

open Filter
open scoped Topology

namespace PrimeSumBound

/-- The quadratic bound applied to a set attaining the minimum. -/
theorem IsExtremal.card_le_three_mul_sq_add_two {f : ℕ → ℕ}
    (hf : IsExtremal f) (n : ℕ) : n ≤ 3 * (f n) ^ 2 + 2 := by
  obtain ⟨A, hA, hmin⟩ := hf.minimum_attained n
  have hbound := card_le_three_mul_primeFactors_card_sq_add_two A
  change A.card ≤ 3 * (pairSumProduct A).primeFactors.card ^ 2 + 2 at hbound
  simpa only [hA, hmin] using hbound

/-- Any natural-valued function satisfying this quadratic lower bound grows
faster than the logarithm. -/
theorem tendsto_div_log_of_quadratic_bound (f : ℕ → ℕ)
    (hf : ∀ n, n ≤ 3 * (f n) ^ 2 + 2) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let c : ℝ := max b 1
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_right b 1)
  have hlim : Tendsto
      (fun n : ℕ => 3 * c ^ 2 * Real.log (n : ℝ) ^ 2 / ((n : ℝ) - 2))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, one_mul, ← sub_eq_add_neg, mul_zero, mul_div_assoc]
      using h.const_mul (3 * c ^ 2)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      3 * c ^ 2 * Real.log (n : ℝ) ^ 2 / ((n : ℝ) - 2) < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall, eventually_ge_atTop (3 : ℕ)] with n hsmall hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hnum : 3 * c ^ 2 * Real.log (n : ℝ) ^ 2 < (n : ℝ) - 2 := by
    simpa only [one_mul] using
      (div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 2)).mp hsmall
  have hbound : (n : ℝ) ≤ 3 * (f n : ℝ) ^ 2 + 2 := by exact_mod_cast hf n
  have hsq : (c * Real.log (n : ℝ)) ^ 2 < (f n : ℝ) ^ 2 := by
    nlinarith only [hnum, hbound]
  have hcle : c * Real.log (n : ℝ) ≤ (f n : ℝ) :=
    (sq_le_sq₀ (mul_nonneg hc.le hlog.le) (Nat.cast_nonneg _)).mp hsq.le
  apply (le_div_iff₀ hlog).mpr
  exact (mul_le_mul_of_nonneg_right (le_max_left b 1) hlog.le).trans hcle

/-- The extremal prime-support function is superlogarithmic. -/
theorem IsExtremal.tendsto_div_log_atTop {f : ℕ → ℕ} (hf : IsExtremal f) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop :=
  tendsto_div_log_of_quadratic_bound f hf.card_le_three_mul_sq_add_two

end PrimeSumBound

#print axioms PrimeSumBound.IsExtremal.tendsto_div_log_atTop
