import Submission.ConverseDefs

/-!
# Uniform bounds for the prime-support weight

Splitting the prime factors at `M ^ 2` bounds the small-prime contribution by
`M ^ 2` and the remaining contribution by `log n / (M * log 2)`. In particular,
the coefficient of `log n` can be made arbitrarily small, uniformly in positive `n`.
-/

set_option autoImplicit false

namespace Erdos821Converse

open scoped BigOperators

/-- The number of distinct prime factors is at most `log n / log 2`. -/
theorem primeFactors_card_le_log (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hpow : 2 ^ n.primeFactors.card ≤ n := by
    calc
      2 ^ n.primeFactors.card ≤ ∏ q ∈ n.primeFactors, q :=
        Finset.pow_card_le_prod _ _ _ fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hpowR : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by
    exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n.primeFactors.card) hpowR
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

/-- A cutoff bound for the sum of reciprocal square roots of the prime factors. -/
theorem support_weight_le (n M : ℕ) (hn : 0 < n) (hM : 1 ≤ M) :
    (∑ q ∈ n.primeFactors, (q : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      (M : ℝ) ^ 2 + Real.log (n : ℝ) / ((M : ℝ) * Real.log 2) := by
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhead_card : (n.primeFactors.filter (fun q => q ≤ M ^ 2)).card ≤ M ^ 2 := by
    calc
      (n.primeFactors.filter (fun q => q ≤ M ^ 2)).card ≤ (Finset.Icc 1 (M ^ 2)).card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨hq, hqM⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors hq, hqM⟩
      _ = M ^ 2 := by simp
  have hhead : (∑ q ∈ n.primeFactors.filter (fun q => q ≤ M ^ 2),
      (q : ℝ) ^ (-(1 / 2 : ℝ))) ≤ (M : ℝ) ^ 2 := by
    calc
      (∑ q ∈ n.primeFactors.filter (fun q => q ≤ M ^ 2), (q : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          ∑ _q ∈ n.primeFactors.filter (fun q => q ≤ M ^ 2), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        apply Real.rpow_le_one_of_one_le_of_nonpos
        · exact_mod_cast Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        · norm_num
      _ = ((n.primeFactors.filter (fun q => q ≤ M ^ 2)).card : ℝ) := by simp
      _ ≤ (M : ℝ) ^ 2 := by exact_mod_cast hhead_card
  have htail_weight (q : ℕ) (hq : ¬ q ≤ M ^ 2) :
      (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / (M : ℝ) := by
    calc
      (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((M : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        apply Real.rpow_le_rpow_of_nonpos (by positivity)
        · exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hq))
        · norm_num
      _ = 1 / (M : ℝ) := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg M)]
        norm_num [Real.rpow_neg_one, one_div]
  have htail : (∑ q ∈ n.primeFactors.filter (fun q => ¬ q ≤ M ^ 2),
      (q : ℝ) ^ (-(1 / 2 : ℝ))) ≤ Real.log (n : ℝ) / ((M : ℝ) * Real.log 2) := by
    calc
      (∑ q ∈ n.primeFactors.filter (fun q => ¬ q ≤ M ^ 2), (q : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          ∑ _q ∈ n.primeFactors.filter (fun q => ¬ q ≤ M ^ 2), (1 / (M : ℝ)) :=
        Finset.sum_le_sum fun q hq => htail_weight q (Finset.mem_filter.mp hq).2
      _ = ((n.primeFactors.filter (fun q => ¬ q ≤ M ^ 2)).card : ℝ) * (1 / (M : ℝ)) := by
        simp
      _ ≤ (n.primeFactors.card : ℝ) * (1 / (M : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun q => ¬ q ≤ M ^ 2) n.primeFactors)
      _ ≤ (Real.log (n : ℝ) / Real.log 2) * (1 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (primeFactors_card_le_log n hn) (by positivity)
      _ = Real.log (n : ℝ) / ((M : ℝ) * Real.log 2) := by
        simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
        ring
  calc
    (∑ q ∈ n.primeFactors, (q : ℝ) ^ (-(1 / 2 : ℝ))) =
        (∑ q ∈ n.primeFactors.filter (fun q => q ≤ M ^ 2), (q : ℝ) ^ (-(1 / 2 : ℝ))) +
          ∑ q ∈ n.primeFactors.filter (fun q => ¬ q ≤ M ^ 2), (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (M : ℝ) ^ 2 + Real.log (n : ℝ) / ((M : ℝ) * Real.log 2) := add_le_add hhead htail

/-- The prime-support weight has an affine logarithmic bound with any positive slope. -/
theorem support_weight_affine_log_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      (∑ q ∈ n.primeFactors, (q : ℝ) ^ (-(1 / 2 : ℝ))) ≤ C + η * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_ge (max (1 : ℝ) (1 / (η * Real.log 2)))
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := by exact_mod_cast hM1R
  have hMη : 1 / (η * Real.log 2) ≤ (M : ℝ) := (le_max_right _ _).trans hM
  have hcoef : 1 / ((M : ℝ) * Real.log 2) ≤ η := by
    apply (div_le_iff₀ (mul_pos (by linarith : (0 : ℝ) < M) hlog2)).mpr
    have h := (div_le_iff₀ (mul_pos hη hlog2)).mp hMη
    nlinarith
  refine ⟨(M : ℝ) ^ 2, ?_⟩
  intro n hn
  calc
    (∑ q ∈ n.primeFactors, (q : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        (M : ℝ) ^ 2 + Real.log (n : ℝ) / ((M : ℝ) * Real.log 2) :=
      support_weight_le n M hn hM1
    _ ≤ (M : ℝ) ^ 2 + η * Real.log (n : ℝ) := by
      apply add_le_add le_rfl
      calc
        Real.log (n : ℝ) / ((M : ℝ) * Real.log 2) =
            (1 / ((M : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by ring
        _ ≤ η * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (Real.log_natCast_nonneg n)

end Erdos821Converse
