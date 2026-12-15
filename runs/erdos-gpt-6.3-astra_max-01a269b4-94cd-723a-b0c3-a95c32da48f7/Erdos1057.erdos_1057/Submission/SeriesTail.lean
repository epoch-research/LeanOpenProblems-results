import Submission.PrimeSeries

namespace Erdos1057

private theorem series_term_nonneg (A y p : ℕ) :
    0 ≤ if p.Prime then gcdWeight A y.factorial p else 0 := by
  unfold gcdWeight
  split <;> positivity

private theorem series_term_le {A : ℕ} (hA : 2 ≤ A) (y p : ℕ) :
    (if p.Prime then gcdWeight A y.factorial p else 0) ≤
      (p : ℝ) ^ (-3 / 2 : ℝ) * y.factorial := by
  split
  · rename_i hp
    have h : (2 : ℝ) ≤ A := by exact_mod_cast hA
    have he : 1 / (A : ℝ) - 2 ≤ -3 / 2 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h]
    unfold gcdWeight
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) he)
      (Nat.cast_le.mpr (Nat.gcd_le_right _ (Nat.factorial_pos y)))
      (by positivity) (by positivity)
  · positivity

private theorem series_summable {A : ℕ} (hA : 2 ≤ A) (y : ℕ) :
    Summable (fun p : ℕ => if p.Prime then gcdWeight A y.factorial p else 0) := by
  exact Summable.of_nonneg_of_le (series_term_nonneg A y) (series_term_le hA y)
    ((Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_right _)

theorem series_lower_finite {A y : ℕ} (hA : 2 ≤ A) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, gcdWeight A y.factorial p) ≤ primeSeries A y := by
  refine le_trans ?_ ((series_summable hA y).sum_le_tsum P
    (fun p _ => series_term_nonneg A y p))
  exact le_of_eq (Finset.sum_congr rfl (fun p hp => (if_pos (hP p hp)).symm))

private theorem series_tail_le {A y p : ℕ} (hA : 2 ≤ A) (hp : y.factorial ^ 4 < p) :
    (if p.Prime then gcdWeight A y.factorial p else 0) ≤ (p : ℝ) ^ (-5 / 4 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_le _).trans_lt hp
  have hroot : (y.factorial : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (y.factorial : ℝ) = ((y.factorial : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp.le) (by norm_num)
  calc
    _ ≤ (p : ℝ) ^ (-3 / 2 : ℝ) * y.factorial := series_term_le hA y p
    _ ≤ (p : ℝ) ^ (-3 / 2 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by rw [← Real.rpow_add hp']; norm_num

theorem series_upper_finite : ∃ C : ℝ, ∀ A y : ℕ, 2 ≤ A →
    ∀ B : ℝ, (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ (y.factorial)^4) → (∑ p ∈ P, gcdWeight A y.factorial p) ≤ B) →
    primeSeries A y ≤ B + C := by
  refine ⟨∑' p : ℕ, (p : ℝ) ^ (-5 / 4 : ℝ), ?_⟩
  intro A y hA B hB
  apply (series_summable hA y).tsum_le_of_sum_le
  intro S
  have hs := hB (S.filter (fun p => p.Prime ∧ p ≤ y.factorial ^ 4)) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have ht := (Real.summable_nat_rpow.mpr (by norm_num : (-5 / 4 : ℝ) < -1)).sum_le_tsum
    S (fun _ _ => by positivity)
  refine le_trans ?_ (add_le_add hs ht)
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p _ => ?_)
  by_cases h : p.Prime ∧ p ≤ y.factorial ^ 4
  · rw [if_pos h, if_pos h.1]
    exact le_add_of_nonneg_right (by positivity)
  rw [if_neg h, zero_add]
  by_cases hprime : p.Prime
  · exact series_tail_le hA (lt_of_not_ge (fun hle => h ⟨hprime, hle⟩))
  rw [if_neg hprime]
  positivity

end Erdos1057
