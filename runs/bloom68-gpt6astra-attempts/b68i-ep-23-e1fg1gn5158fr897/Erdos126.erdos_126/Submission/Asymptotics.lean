import Submission.Extremal

/-!
# Asymptotics from the polynomial cardinality bound

A degree-five polynomial bound for the cardinality forces the extremal
prime-factor count to grow faster than the logarithm of the cardinality.
-/

namespace Erdos126Aux

open Filter
open scoped Topology

/-- A polynomial upper bound for `n` in terms of `f n` forces
`f n / log n` to tend to positive infinity. -/
theorem tendsto_div_log_of_polynomial_bound {f : ℕ → ℕ}
    (h : ∀ n, n ≤ 2 + 32 * (f n) ^ 3 * (f n + 1) ^ 2) :
    Tendsto (fun n : ℕ ↦ (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hpoly (n : ℕ) : (n : ℝ) ≤ 34 * ((f n : ℝ) + 1) ^ 5 := by
    have hf0 : 0 ≤ (f n : ℝ) := Nat.cast_nonneg _
    have hn : (n : ℝ) ≤ 2 + 32 * (f n : ℝ) ^ 3 * ((f n : ℝ) + 1) ^ 2 := by
      exact_mod_cast h n
    have hprod : (f n : ℝ) ^ 3 * ((f n : ℝ) + 1) ^ 2 ≤
        ((f n : ℝ) + 1) ^ 5 := by
      calc
        _ ≤ ((f n : ℝ) + 1) ^ 3 * ((f n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hf0 (by linarith) 3) (sq_nonneg _)
        _ = _ := by ring
    have hone : (1 : ℝ) ≤ ((f n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hsmall : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 5 / (n : ℝ))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ ↦ Real.log x ^ 5 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero
    exact hr.comp hnat
  refine tendsto_atTop.mpr ?_
  intro C
  have hlim : Tendsto
      (fun n : ℕ ↦ (34 * (C + 1) ^ 5) * (Real.log (n : ℝ) ^ 5 / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hsmall.const_mul (34 * (C + 1) ^ 5)
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hlog.eventually_ge_atTop 1, hnat.eventually_gt_atTop 0] with n hn hlogn hn0
  have hlogpos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn
  apply (le_div_iff₀ hlogpos).mpr
  by_contra hnot
  have hfsmall : (f n : ℝ) < C * Real.log (n : ℝ) := lt_of_not_ge hnot
  have hfsmall' : (f n : ℝ) + 1 ≤ (C + 1) * Real.log (n : ℝ) := by
    nlinarith only [hfsmall, hlogn]
  have hpow : ((f n : ℝ) + 1) ^ 5 ≤ ((C + 1) * Real.log (n : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hfsmall' 5
  have hbound : (n : ℝ) ≤ 34 * (C + 1) ^ 5 * Real.log (n : ℝ) ^ 5 := by
    calc
      _ ≤ 34 * ((f n : ℝ) + 1) ^ 5 := hpoly n
      _ ≤ 34 * ((C + 1) * Real.log (n : ℝ)) ^ 5 :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = _ := by ring
  have hlt : 34 * (C + 1) ^ 5 * Real.log (n : ℝ) ^ 5 < (n : ℝ) := by
    have hdiv : (34 * (C + 1) ^ 5 * Real.log (n : ℝ) ^ 5) / (n : ℝ) < 1 := by
      simpa only [mul_div_assoc] using hn
    simpa only [one_mul] using (div_lt_iff₀ hn0).mp hdiv
  exact (not_lt_of_ge hbound) hlt

/-- Apply the polynomial-bound limit to any greatest universal lower bound
for `primeSumCount`, using a finite set attaining that bound. -/
theorem tendsto_div_log_of_primeSumCount_polynomial_bound {f : ℕ → ℕ}
    (hf : ∀ n : ℕ,
      IsGreatest {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ primeSumCount A} (f n))
    (hcount : ∀ A : Finset ℕ,
      A.card ≤ 2 + 32 * (primeSumCount A) ^ 3 * (primeSumCount A + 1) ^ 2) :
    Tendsto (fun n : ℕ ↦ (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  apply tendsto_div_log_of_polynomial_bound
  intro n
  obtain ⟨A, hA, hcountA⟩ := attained_of_isGreatest (hf n)
  simpa only [hA, hcountA] using hcount A

end Erdos126Aux
