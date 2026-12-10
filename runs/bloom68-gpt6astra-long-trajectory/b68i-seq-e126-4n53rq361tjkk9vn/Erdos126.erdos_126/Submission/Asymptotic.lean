import FormalConjecturesUtil

/-!
# Polynomial lower growth dominates the logarithm

The main cubic interface is `Erdos126.tendsto_div_log_of_cubic_bound`:
if `n ≤ C * (f n + 1)^3 + 1` for every natural number `n`, then
`(f n : ℝ) / Real.log n` tends to `+∞`. The constant `C` is arbitrary;
in particular it can be `8`, `16`, or `100`. An existential-constant
version is `Erdos126.tendsto_div_log_of_exists_cubic_bound`.

The proof works for every fixed natural-number degree, takes logarithms
of the polynomial bound, and uses the limit of `log x / (x - 1)`.
No monotonicity of `f` is required.

The final two lemmas concern an arbitrary natural-valued cost on finite
subsets of `ℕ`: a minimum at fixed cardinality is attained, and therefore
any greatest universal lower bound is attained. This file is independent
of the problem-specific definitions in `Submission.Spec`.
-/

open Filter Topology

namespace Erdos126

/-- If the index is bounded by a fixed polynomial in `f n + 1`, then
`f n / log n` tends to `+∞`. No monotonicity of `f` is needed.
Positivity assumptions on `C` and `d` are unnecessary: their degenerate
cases are already excluded by the bound for all `n`. -/
theorem tendsto_div_log_of_polynomial_bound (f : ℕ → ℕ) (C d : ℕ)
    (hbound : ∀ n, n ≤ C * (f n + 1) ^ d + 1) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  -- The polynomial bound first forces `f` itself to tend to infinity.
  have hf_nat : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (C * (b + 1) ^ d + 2)] with n hn
    by_contra h
    have hfn : f n + 1 ≤ b + 1 := by omega
    have hpow := Nat.pow_le_pow_left hfn d
    have hupper := (hbound n).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left C hpow) 1)
    omega
  have hf : Tendsto (fun n => (f n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hf_nat
  have hf_add : Tendsto (fun n => (f n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 hf
  have hlog : Tendsto (fun n => Real.log ((f n : ℝ) + 1) / (f n : ℝ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hf_add
  have hconst : Tendsto (fun n => Real.log ((C : ℝ) + 1) / (f n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf
  -- Absorb the additive `1` into the coefficient, then take logarithms.
  have hratio : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (f n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      (show Tendsto
        (fun n => Real.log ((C : ℝ) + 1) / (f n : ℝ) +
          (d : ℝ) * (Real.log ((f n : ℝ) + 1) / (f n : ℝ)))
        atTop (𝓝 0) from by simpa using hconst.add (hlog.const_mul (d : ℝ)))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hboundR : (n : ℝ) ≤ (C : ℝ) * ((f n : ℝ) + 1) ^ d + 1 := by
        exact_mod_cast hbound n
      have hpow : (1 : ℝ) ≤ ((f n : ℝ) + 1) ^ d :=
        one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
      have hupper : (n : ℝ) ≤ ((C : ℝ) + 1) * ((f n : ℝ) + 1) ^ d := by
        nlinarith
      have hn_pos : (0 : ℝ) < n := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
      have hlog_le := Real.log_le_log hn_pos hupper
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le
        (Nat.cast_nonneg (f n) : (0 : ℝ) ≤ f n)
      simpa only [add_div, mul_div_assoc] using hdiv
  -- The reciprocal of a positive function tending to zero tends to infinity.
  have hratio_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (f n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hf.eventually_gt_atTop 0] with n hn hfn
    exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) hfn
  have hright : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (f n : ℝ))
      atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hratio, hratio_pos⟩
  simpa only [Pi.inv_def, inv_div] using hright.inv_tendsto_nhdsGT_zero

/-- The cubic specialization, with any fixed natural coefficient.
For the bound with coefficient `8`, use this with `C := 8`. -/
theorem tendsto_div_log_of_cubic_bound (f : ℕ → ℕ) {C : ℕ}
    (hbound : ∀ n, n ≤ C * (f n + 1) ^ 3 + 1) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop :=
  tendsto_div_log_of_polynomial_bound f C 3 hbound

/-- An existential positive cubic coefficient is enough for growth faster
than the logarithm. -/
theorem tendsto_div_log_of_exists_cubic_bound (f : ℕ → ℕ)
    (hbound : ∃ C : ℕ, 0 < C ∧ ∀ n, n ≤ C * (f n + 1) ^ 3 + 1) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  obtain ⟨C, _, hC⟩ := hbound
  exact tendsto_div_log_of_cubic_bound f (C := C) hC

/-- Any natural-valued cost attains a minimum among finite subsets of `ℕ`
of a fixed cardinality. -/
theorem exists_finset_card_min (cost : Finset ℕ → ℕ) (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ ∀ B : Finset ℕ, B.card = n → cost A ≤ cost B := by
  classical
  have hex : ∃ k, ∃ A : Finset ℕ, A.card = n ∧ cost A = k :=
    ⟨cost (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩
  obtain ⟨A, hA, hcost⟩ := Nat.find_spec hex
  refine ⟨A, hA, ?_⟩
  intro B hB
  rw [hcost]
  exact Nat.find_min' hex ⟨B, hB, rfl⟩

/-- A greatest universal lower bound for a natural-valued cost is attained.
This can be applied directly to a prime-support cardinality cost. -/
theorem exists_finset_card_cost_eq_of_isGreatest (cost : Finset ℕ → ℕ) {n m : ℕ}
    (hm : IsGreatest {k : ℕ | ∀ A : Finset ℕ, A.card = n → k ≤ cost A} m) :
    ∃ A : Finset ℕ, A.card = n ∧ cost A = m := by
  obtain ⟨A, hA, hmin⟩ := exists_finset_card_min cost n
  exact ⟨A, hA, le_antisymm (hm.2 hmin) (hm.1 A hA)⟩

end Erdos126

#print axioms Erdos126.tendsto_div_log_of_polynomial_bound
#print axioms Erdos126.tendsto_div_log_of_cubic_bound
#print axioms Erdos126.tendsto_div_log_of_exists_cubic_bound
#print axioms Erdos126.exists_finset_card_min
#print axioms Erdos126.exists_finset_card_cost_eq_of_isGreatest
