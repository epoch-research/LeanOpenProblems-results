import Submission.Arithmetic

/-!
# From the cubic cardinality bound to the conjectured limit

Removing zero extends the cardinality bound to natural-number sets.
The resulting cubic lower bound grows faster than the logarithm.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Erdos126Aux

/-- The off-diagonal product is nonzero, even when the set contains zero. -/
lemma sum_product_ne_zero (A : Finset ℕ) :
    (∏ ab ∈ A.offDiag, (ab.1 + ab.2)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  omega

/-- Removing zero extends the polynomial bound to finite sets of naturals. -/
theorem natural_card_bound (A : Finset ℕ) :
    A.card ≤ 16 * (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card ^ 3 + 2 := by
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    have h := Finset.pred_card_le_card_erase (s := A) (a := 0)
    omega
  by_cases hsmall : (A.erase 0).card < 2
  · omega
  have hpos : ∀ a ∈ A.erase 0, 0 < a := by
    intro a ha
    have h := (Finset.mem_erase.mp ha).1
    omega
  have hb := positive_card_bound (A.erase 0) hpos (by omega)
  have hsub : (A.erase 0).offDiag ⊆ A.offDiag := by
    intro ab hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    exact Finset.mem_offDiag.mpr
      ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hne⟩
  have hdvd := Finset.prod_dvd_prod_of_subset (A.erase 0).offDiag A.offDiag
    (fun ab : ℕ × ℕ => ab.1 + ab.2) hsub
  have hcount := Finset.card_le_card (Nat.primeFactors_mono hdvd (sum_product_ne_zero A))
  have hpow := Nat.pow_le_pow_left hcount 3
  nlinarith

/-- Any polynomial lower bound of this form dominates the logarithm. -/
theorem ratio_tendsto_of_cubic_bound (f : ℕ → ℕ)
    (hf : ∀ n, n ≤ 16 * (f n) ^ 3 + 2) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 3 / ((n : ℝ) - 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, sub_eq_add_neg] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 3 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply tendsto_atTop.2
  intro b
  let K : ℝ := max b 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hc : 0 < 16 * K ^ 3 := by positivity
  have hevent : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ^ 3 / ((n : ℝ) - 2) < 1 / (16 * K ^ 3) :=
    hlim.eventually (eventually_lt_nhds (one_div_pos.mpr hc))
  filter_upwards [hevent, eventually_ge_atTop 3] with n hn hn3
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsmall : Real.log (n : ℝ) ^ 3 * (16 * K ^ 3) < (n : ℝ) - 2 := by
    have h := (div_lt_div_iff₀ hn2 hc).mp hn
    simpa only [one_mul] using h
  have hbound : (n : ℝ) ≤ 16 * (f n : ℝ) ^ 3 + 2 := by exact_mod_cast hf n
  have hquot : K ≤ (f n : ℝ) / Real.log (n : ℝ) := by
    by_contra h
    have hlt : (f n : ℝ) < K * Real.log (n : ℝ) :=
      (div_lt_iff₀ hlog).mp (lt_of_not_ge h)
    have hpow : (f n : ℝ) ^ 3 ≤ (K * Real.log (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 3
    rw [mul_pow] at hpow
    nlinarith
  exact (le_max_left b 1).trans hquot

end Erdos126Aux
