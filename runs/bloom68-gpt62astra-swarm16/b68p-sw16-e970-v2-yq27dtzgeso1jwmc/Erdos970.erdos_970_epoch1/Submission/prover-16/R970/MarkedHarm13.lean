import FormalConjecturesUtil

/-!
# A lower bound for the harmonic sum avoiding finitely many primes

Among the current survivors, those divisible by a new prime `p` are contained
in the dilate of the survivor set by `p`. Their harmonic mass is therefore at
most `1 / p` times the current mass, even with a finite cutoff.
-/

namespace Erdos970.MarkedSmall

open Finset

private def survivors (F : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => ∀ p ∈ F, ¬ p ∣ n

private lemma survivors_insert (F : Finset ℕ) (X p : ℕ) :
    survivors (insert p F) X = (survivors F X).filter (fun n => ¬ p ∣ n) := by
  ext n
  simp [survivors, and_assoc, and_left_comm, and_comm]

/-- The old survivors that are multiples of `p` lose a factor `p` in weight
when compared to their distinct quotients. -/
private lemma multiples_mass_le (F : Finset ℕ) (X p : ℕ) (hp : 0 < p) :
    (∑ n ∈ survivors F X with p ∣ n, 1 / (n : ℝ)) ≤
      (1 / (p : ℝ)) * ∑ n ∈ survivors F X, 1 / (n : ℝ) := by
  have hsub : (survivors F X).filter (p ∣ ·) ⊆ (survivors F X).image (p * ·) := by
    intro n hn
    obtain ⟨hn, k, rfl⟩ := mem_filter.mp hn
    obtain ⟨hI, hF⟩ := mem_filter.mp hn
    obtain ⟨hpos, hX⟩ := mem_Icc.mp hI
    have hkn : k ∣ p * k := dvd_mul_left k p
    refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact Nat.pos_of_mul_pos_left hpos
    · exact (Nat.le_of_dvd hpos hkn).trans hX
    · exact fun q hq hqk => hF q hq (hqk.trans hkn)
  calc
    _ ≤ ∑ n ∈ (survivors F X).image (p * ·), 1 / (n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = _ := by
      rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h), mul_sum]
      simp only [Nat.cast_mul, one_div, mul_inv]

private lemma factor_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ 1 - 1 / (p : ℝ) := by
  rw [one_div]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le))

/-- Sifting out `F` preserves at least the Euler-product fraction of the harmonic mass. -/
theorem rough_harmonic_lower (F : Finset ℕ) (hp : ∀ p ∈ F, p.Prime) (X : ℕ) :
    (∏ p ∈ F, (1 - 1 / (p : ℝ))) * (∑ n ∈ Finset.Icc 1 X, 1 / (n : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 X with (∀ p ∈ F, ¬ p ∣ n), 1 / (n : ℝ) := by
  change _ ≤ ∑ n ∈ survivors F X, 1 / (n : ℝ)
  induction F using Finset.induction_on with
  | empty => simp [survivors]
  | insert p F hpF ih =>
    have hprime := hp p (mem_insert_self p F)
    have hF := ih fun q hq => hp q (mem_insert_of_mem hq)
    rw [prod_insert hpF, mul_assoc]
    calc
      _ ≤ (1 - 1 / (p : ℝ)) * ∑ n ∈ survivors F X, 1 / (n : ℝ) :=
        mul_le_mul_of_nonneg_left hF (factor_nonneg hprime)
      _ ≤ _ := by
        rw [survivors_insert, sub_mul, one_mul]
        have hsplit := sum_filter_add_sum_filter_not (survivors F X) (p ∣ ·) (fun n => 1 / (n : ℝ))
        linarith only [hsplit, multiples_mass_le F X p hprime.pos]

/-- The finite Euler product times `log (X + 1)` is also a lower bound. -/
theorem rough_harmonic_lower_log (F : Finset ℕ) (hp : ∀ p ∈ F, p.Prime) (X : ℕ) :
    (∏ p ∈ F, (1 - 1 / (p : ℝ))) * Real.log ((X : ℝ) + 1) ≤
      ∑ n ∈ Finset.Icc 1 X with (∀ p ∈ F, ¬ p ∣ n), 1 / (n : ℝ) := by
  refine le_trans ?_ (rough_harmonic_lower F hp X)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p h => factor_nonneg (hp p h))
  simpa only [Nat.cast_add_one, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, one_div] using log_add_one_le_harmonic X

/-- At cutoff `⌊U ^ (1 / c)⌋₊`, the logarithmic factor can be taken to be `log U / c`. -/
theorem rough_harmonic_lower_log_rpow (F : Finset ℕ) (hp : ∀ p ∈ F, p.Prime)
    (U c : ℝ) (hU : 0 < U) :
    (∏ p ∈ F, (1 - 1 / (p : ℝ))) * (Real.log U / c) ≤
      ∑ n ∈ Finset.Icc 1 ⌊U ^ (1 / c)⌋₊ with (∀ p ∈ F, ¬ p ∣ n), 1 / (n : ℝ) := by
  refine le_trans ?_ (rough_harmonic_lower_log F hp _)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p h => factor_nonneg (hp p h))
  calc
    Real.log U / c = Real.log (U ^ (1 / c)) := by rw [Real.log_rpow hU]; ring
    _ ≤ _ := Real.log_le_log (Real.rpow_pos_of_pos hU _) (Nat.lt_floor_add_one _).le

end Erdos970.MarkedSmall

#print axioms Erdos970.MarkedSmall.rough_harmonic_lower
#print axioms Erdos970.MarkedSmall.rough_harmonic_lower_log
#print axioms Erdos970.MarkedSmall.rough_harmonic_lower_log_rpow
