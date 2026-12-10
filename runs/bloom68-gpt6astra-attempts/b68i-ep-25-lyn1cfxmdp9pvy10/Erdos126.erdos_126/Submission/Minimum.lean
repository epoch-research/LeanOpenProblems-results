import Submission.PrimeBound

/-!
# The attained minimum in Erdős problem 126

The extremal function exists and is unique. This file gives an attained-minimum
model, its elementary lower bound, and an equivalent uniform finite-set form of
the conjectured asymptotic estimate. No superlogarithmic estimate is asserted.
-/

open Filter

namespace Erdos126.Aux

/-- Number of different primes dividing the product of the distinct pair sums. -/
def sumPrimeCount (A : Finset ℕ) : ℕ :=
  (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card

lemma exists_sumPrimeCount (n : ℕ) : ∃ m, ∃ A : Finset ℕ,
    A.card = n ∧ sumPrimeCount A = m :=
  ⟨_, Finset.range n, Finset.card_range n, rfl⟩

/-- The minimum is over a nonempty family of natural numbers, and is attained. -/
noncomputable def minSumPrimeCount (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_sumPrimeCount n)

lemma minSumPrimeCount_attained (n : ℕ) : ∃ A : Finset ℕ,
    A.card = n ∧ sumPrimeCount A = minSumPrimeCount n := by
  classical
  exact Nat.find_spec (exists_sumPrimeCount n)

lemma minSumPrimeCount_le {A : Finset ℕ} {n : ℕ} (hA : A.card = n) :
    minSumPrimeCount n ≤ sumPrimeCount A := by
  classical
  exact Nat.find_min' (exists_sumPrimeCount n) ⟨A, hA, rfl⟩

lemma minSumPrimeCount_isGreatest (n : ℕ) :
    IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ sumPrimeCount A}
      (minSumPrimeCount n) := by
  refine ⟨fun A hA => minSumPrimeCount_le hA, ?_⟩
  intro m hm
  obtain ⟨A, hA, hcount⟩ := minSumPrimeCount_attained n
  simpa only [hcount] using hm A hA

lemma isGreatest_iff_eq_minSumPrimeCount {n m : ℕ} :
    IsGreatest {k | ∀ A : Finset ℕ, A.card = n → k ≤ sumPrimeCount A} m ↔
      m = minSumPrimeCount n := by
  constructor
  · exact fun h => h.unique (minSumPrimeCount_isGreatest n)
  · rintro rfl
    exact minSumPrimeCount_isGreatest n

lemma sumPrimeCount_mono : Monotone sumPrimeCount := by
  intro A B hAB
  apply Finset.card_le_card
  apply Nat.primeFactors_mono _ (offDiag_sum_prod_ne_zero B)
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.offDiag_mono hAB)

lemma minSumPrimeCount_mono : Monotone minSumPrimeCount := by
  intro m n hmn
  obtain ⟨A, hA, hcount⟩ := minSumPrimeCount_attained n
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (hA ▸ hmn)
  calc
    minSumPrimeCount m ≤ sumPrimeCount B := minSumPrimeCount_le hB
    _ ≤ sumPrimeCount A := sumPrimeCount_mono hBA
    _ = minSumPrimeCount n := hcount

lemma le_two_pow_minSumPrimeCount_add_one (n : ℕ) :
    n ≤ 2 ^ minSumPrimeCount n + 1 := by
  obtain ⟨A, hA, hcount⟩ := minSumPrimeCount_attained n
  have hbound : A.card ≤ 2 ^ sumPrimeCount A + 1 :=
    card_le_two_pow_card_primeFactors_offDiag_sum_prod_add_one A
  simpa only [hA, hcount] using hbound

lemma minSumPrimeCount_tendsto_atTop : Tendsto minSumPrimeCount atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨2 ^ k + 2, fun n hn => ?_⟩
  have hbound := le_two_pow_minSumPrimeCount_add_one n
  by_contra! hk
  have hpow : 2 ^ minSumPrimeCount n ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) hk.le
  omega

lemma log_le_minSumPrimeCount_mul_log_two {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) - 1) ≤ (minSumPrimeCount n : ℝ) * Real.log 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : (n : ℝ) ≤ 2 ^ minSumPrimeCount n + 1 := by
    exact_mod_cast le_two_pow_minSumPrimeCount_add_one n
  have := Real.log_le_log (by linarith : 0 < (n : ℝ) - 1)
    (by linarith : (n : ℝ) - 1 ≤ 2 ^ minSumPrimeCount n)
  simpa only [Real.log_pow] using this

/-- The target limit is exactly a uniform superlogarithmic estimate for all finite sets.
This equivalence isolates the mathematical estimate still required in the problem. -/
lemma tendsto_minSumPrimeCount_div_log_iff :
    Tendsto (fun n : ℕ => (minSumPrimeCount n : ℝ) / Real.log n) atTop atTop ↔
      ∀ C : ℝ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card →
        C * Real.log A.card ≤ sumPrimeCount A := by
  rw [tendsto_atTop_atTop]
  constructor
  · intro h C
    obtain ⟨N, hN⟩ := h C
    refine ⟨max N 2, fun A hA => ?_⟩
    have hN' : N ≤ A.card := le_trans (le_max_left _ _) hA
    have htwo : 2 ≤ A.card := le_trans (le_max_right _ _) hA
    have hlog : 0 < Real.log (A.card : ℝ) := Real.log_pos (by exact_mod_cast
      (lt_of_lt_of_le (by decide : 1 < 2) htwo))
    have hmin := (le_div_iff₀ hlog).mp (hN A.card hN')
    have hcount : (minSumPrimeCount A.card : ℝ) ≤ sumPrimeCount A := by
      exact_mod_cast minSumPrimeCount_le (A := A) rfl
    exact hmin.trans hcount
  · intro h C
    obtain ⟨N, hN⟩ := h C
    refine ⟨max N 2, fun n hn => ?_⟩
    obtain ⟨A, hA, hcount⟩ := minSumPrimeCount_attained n
    have hN' : N ≤ n := le_trans (le_max_left _ _) hn
    have htwo : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast
      (lt_of_lt_of_le (by decide : 1 < 2) htwo))
    apply (le_div_iff₀ hlog).mpr
    simpa only [hA, hcount] using hN A (hA ▸ hN')

end Erdos126.Aux
