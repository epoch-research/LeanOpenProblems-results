import FormalConjecturesUtil

/-!
# Second moment of the pair factor

Expand the prime factors as a sum over subsets. Each subset contributes only
on multiples of its product, giving a second inverse power of every prime.
-/

open Finset Real

namespace Erdos5.Sift

noncomputable def pairFactor (h : ℕ) : ℝ :=
  (∏ p ∈ h.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ^ 2

private lemma pairFactor_le (h : ℕ) :
    pairFactor h ^ 2 ≤ ∑ A ∈ h.primeFactors.powerset, ∏ p ∈ A, (30 : ℝ) / p := by
  rw [pairFactor, ← pow_mul, show 2 * 2 = 4 from rfl, ← prod_pow, ← prod_one_add]
  refine prod_le_prod (fun _ _ => by positivity) ?_
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have ht := sub_nonneg.mpr hp2
  field_simp
  linarith only [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]

private lemma subset_count (L : ℕ) (A : Finset ℕ) :
    (#{h ∈ Icc 1 L | A ⊆ h.primeFactors} : ℝ) ≤ L / (∏ p ∈ A, (p : ℝ)) := by
  rw [← Nat.cast_prod]
  refine le_trans ?_ Nat.cast_div_le
  apply Nat.cast_le.mpr
  rw [← Nat.card_multiples']
  apply card_le_card
  intro h hh
  obtain ⟨hh, hA⟩ := mem_filter.mp hh
  obtain ⟨h1, hL⟩ := mem_Icc.mp hh
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hL), Nat.ne_of_gt h1,
    (prod_dvd_prod_of_subset _ _ (fun p => p) hA).trans h.prod_primeFactors_dvd⟩

private lemma pairFactor_sum_le (L : ℕ) :
    ∑ h ∈ Icc 1 L, pairFactor h ^ 2 ≤ L * ∏ p ∈ Icc 1 L, (1 + 30 / (p : ℝ) ^ 2) := by
  calc
    _ ≤ ∑ h ∈ Icc 1 L, ∑ A ∈ h.primeFactors.powerset, ∏ p ∈ A, (30 : ℝ) / p :=
      sum_le_sum fun h _ => pairFactor_le h
    _ = ∑ A ∈ (Icc 1 L).powerset, ∑ h ∈ Icc 1 L with A ⊆ h.primeFactors,
        ∏ p ∈ A, (30 : ℝ) / p := by
      refine sum_comm' ?_
      intro h A
      simp only [mem_powerset, mem_filter, iff_self_and]
      rintro ⟨hh, hA⟩
      exact hA.trans fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hh).2⟩
    _ ≤ _ := by
      rw [prod_one_add, mul_sum]
      refine sum_le_sum fun A _ => ?_
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (subset_count L A) (by positivity)).trans_eq ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, ← prod_div_distrib]
      simp_rw [div_div, sq]

/-- The pair factor has bounded mean square on every initial interval. -/
theorem pairFactor_mean : ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ,
    (∑ h ∈ Icc 1 L, pairFactor h ^ 2) ≤ K * L := by
  have hs : Summable (fun n : ℕ => 30 / (n : ℝ) ^ 2) := by
    simpa only [← mul_div_assoc, mul_one] using
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 30
  refine ⟨exp (∑' n : ℕ, 30 / (n : ℝ) ^ 2), exp_pos _, fun L => ?_⟩
  rw [mul_comm]
  refine (pairFactor_sum_le L).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (exp_monotone (hs.sum_le_tsum (Icc 1 L) (fun _ _ => by positivity)))
  rw [exp_sum]
  refine prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
  rw [add_comm]
  exact add_one_le_exp _

end Erdos5.Sift
