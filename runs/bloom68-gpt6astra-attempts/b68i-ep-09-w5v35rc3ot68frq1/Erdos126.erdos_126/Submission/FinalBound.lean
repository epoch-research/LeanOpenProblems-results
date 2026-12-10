import Submission.ArithmeticKernel

/-! The cardinal bound for nonnegative integers and its asymptotic consequence. -/

noncomputable section

namespace Erdos126Aux

open Filter
open scoped BigOperators

lemma offDiagSumProduct_pos (A : Finset ℕ) : 0 < offDiagSumProduct A := by
  apply Finset.prod_pos
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  omega

/-- Allowing zero costs at most one vertex; the harmless additive constant also
covers sets with at most two elements. -/
theorem finset_card_bound (A : Finset ℕ) :
    A.card ≤ 16 * (offDiagSumProduct A).primeFactors.card ^ 3 + 2 := by
  classical
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact (Finset.card_erase_add_one h0).ge
    · simp [Finset.erase_eq_of_notMem h0]
  by_cases hn : 1 < (A.erase 0).card
  · have hpos : ∀ a ∈ A.erase 0, 0 < a := by
      intro a ha
      have hne := (Finset.mem_erase.mp ha).1
      omega
    have h := positive_finset_card_bound (A.erase 0) hpos hn
    change (A.erase 0).card ≤ 16 * (offDiagSumProduct (A.erase 0)).primeFactors.card ^ 3 at h
    have hdvd : offDiagSumProduct (A.erase 0) ∣ offDiagSumProduct A :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.offDiag_mono (Finset.erase_subset _ _))
    have hp := Finset.card_le_card
      (Nat.primeFactors_mono hdvd (offDiagSumProduct_pos A).ne')
    have hpow := Nat.pow_le_pow_left hp 3
    have hmul := Nat.mul_le_mul_left 16 hpow
    omega
  · omega

/-- A uniform cubic lower bound dominates every constant multiple of the logarithm. -/
theorem tendsto_div_log_of_cubic_bound (f : ℕ → ℕ)
    (hf : ∀ n, n ≤ 16 * (f n) ^ 3 + 2) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  have hlog : (fun n : ℕ => (Real.log (n : ℝ)) ^ 3) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 1) (3 : ℝ) (by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.rpow_ofNat, Real.rpow_one] using h
  apply tendsto_atTop.2
  intro b
  let R : ℝ := max b 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsmall := (hlog.const_mul_left (16 * R ^ 3)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (5 : ℕ)] with n hsmall hn
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsmall' : 16 * R ^ 3 * (Real.log (n : ℝ)) ^ 3 ≤ (1 / 2 : ℝ) * n := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 16 * R ^ 3 * (Real.log (n : ℝ)) ^ 3),
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hsmall
  apply (le_max_left b 1).trans
  change R ≤ (f n : ℝ) / Real.log (n : ℝ)
  by_contra! hbad
  have hfn : (f n : ℝ) < R * Real.log (n : ℝ) := (div_lt_iff₀ hln).mp hbad
  have hcube : (f n : ℝ) ^ 3 ≤ R ^ 3 * (Real.log (n : ℝ)) ^ 3 := by
    calc
      (f n : ℝ) ^ 3 ≤ (R * Real.log (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfn.le 3
      _ = _ := mul_pow _ _ _
  have hbound : (n : ℝ) ≤ 16 * (f n : ℝ) ^ 3 + 2 := by exact_mod_cast hf n
  nlinarith

end Erdos126Aux
