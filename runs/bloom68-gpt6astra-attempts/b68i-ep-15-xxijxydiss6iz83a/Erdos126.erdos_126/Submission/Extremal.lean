import FormalConjecturesUtil

/-!
# Extremal reformulation of the pairwise-sum prime count

The canonical minimum below is attained at each cardinality and is monotone.
The asymptotic reductions in this file are conditional: they do not establish
any super-logarithmic lower bound for the number of primes.
-/

namespace Erdos126Aux

open Filter
open scoped BigOperators

/-- The number of distinct primes in the product of all off-diagonal sums. -/
def sumPrimeCount (A : Finset ℕ) : ℕ :=
  (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card

/-- Distinct natural numbers cannot both be zero, so every factor is positive. -/
lemma sumProduct_pos (A : Finset ℕ) :
    0 < ∏ ab ∈ A.offDiag, (ab.1 + ab.2) := by
  apply Finset.prod_pos
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  omega

lemma sumProduct_ne_zero (A : Finset ℕ) :
    (∏ ab ∈ A.offDiag, (ab.1 + ab.2)) ≠ 0 :=
  (sumProduct_pos A).ne'

/-- Enlarging a finite set cannot remove a prime from its sum product. -/
lemma sumPrimeCount_mono : Monotone sumPrimeCount := by
  intro A B hAB
  apply Finset.card_le_card
  apply Nat.primeFactors_mono _ (sumProduct_ne_zero B)
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.offDiag_mono hAB)

lemma exists_card_count (n : ℕ) :
    ∃ m : ℕ, ∃ A : Finset ℕ, A.card = n ∧ sumPrimeCount A = m :=
  ⟨sumPrimeCount (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩

/-- The least prime count attained by a set of cardinality `n`. -/
noncomputable def canonicalMin (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_card_count n)

/-- The minimum is attained, including at cardinalities zero and one. -/
lemma exists_minimizer (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ sumPrimeCount A = canonicalMin n := by
  classical
  exact Nat.find_spec (exists_card_count n)

lemma canonicalMin_le (A : Finset ℕ) : canonicalMin A.card ≤ sumPrimeCount A := by
  classical
  exact Nat.find_min' (exists_card_count A.card) ⟨A, rfl, rfl⟩

lemma canonicalMin_le_of_card_eq {n : ℕ} (A : Finset ℕ) (hA : A.card = n) :
    canonicalMin n ≤ sumPrimeCount A := by
  rw [← hA]
  exact canonicalMin_le A

lemma exists_minimizing_set (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧
      ∀ B : Finset ℕ, B.card = n → sumPrimeCount A ≤ sumPrimeCount B := by
  obtain ⟨A, hA, hmin⟩ := exists_minimizer n
  refine ⟨A, hA, ?_⟩
  intro B hB
  rw [hmin]
  exact canonicalMin_le_of_card_eq B hB

/-- Restrict a minimizing set to a prescribed smaller cardinality. -/
lemma canonicalMin_mono : Monotone canonicalMin := by
  intro m n hmn
  obtain ⟨A, hA, hmin⟩ := exists_minimizer n
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (hmn.trans_eq hA.symm)
  calc
    canonicalMin m ≤ sumPrimeCount B := canonicalMin_le_of_card_eq B hB
    _ ≤ sumPrimeCount A := sumPrimeCount_mono hBA
    _ = canonicalMin n := hmin

/-- The canonical minimum has exactly the universal-bound characterization
used for the extremal function, with the ordered-pair formula written out. -/
theorem canonicalMin_isGreatest (n : ℕ) :
    IsGreatest
      {m : ℕ | ∀ A : Finset ℕ, A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (canonicalMin n) := by
  constructor
  · intro A hA
    exact canonicalMin_le_of_card_eq A hA
  · intro m hm
    obtain ⟨A, hA, hmin⟩ := exists_minimizer n
    exact (hm A hA).trans_eq hmin

/-- In particular the universal-bound property specifies a unique function. -/
theorem eq_canonicalMin_of_isGreatest (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest
      {m : ℕ | ∀ A : Finset ℕ, A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)) : f = canonicalMin := by
  funext n
  exact (hf n).unique (canonicalMin_isGreatest n)

/-- An exact reduction to uniform lower bounds on sufficiently large sets.
The denominator is only divided out once `n ≥ 2`, so its sign is positive. -/
theorem tendsto_canonicalMin_ratio_iff :
    Tendsto (fun n : ℕ => (canonicalMin n : ℝ) / Real.log (n : ℝ)) atTop atTop ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card →
        (k : ℝ) * Real.log (A.card : ℝ) ≤ (sumPrimeCount A : ℝ) := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp h) (k : ℝ))
    refine ⟨max N 2, ?_⟩
    intro A hA
    have htwo : 2 ≤ A.card := (le_max_right N 2).trans hA
    have hlog : 0 < Real.log (A.card : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < A.card by omega))
    have hbound := (le_div_iff₀ hlog).mp (hN A.card ((le_max_left N 2).trans hA))
    exact hbound.trans (Nat.cast_le.mpr (canonicalMin_le A))
  · intro h
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨k, hbk⟩ := exists_nat_ge b
    obtain ⟨N, hN⟩ := h k
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hlog : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    obtain ⟨A, hA, hmin⟩ := exists_minimizer n
    have hbound : (k : ℝ) * Real.log (n : ℝ) ≤ (canonicalMin n : ℝ) := by
      simpa only [hA, hmin] using hN A (by simpa only [hA] using hn)
    exact hbk.trans ((le_div_iff₀ hlog).mpr hbound)

/-- Arbitrarily small exponential rates imply uniform lower bounds by every
natural multiple of the logarithm. The constant `C` is absorbed by taking the
cardinality sufficiently large. This theorem assumes, rather than proves,
the exponential cardinal bounds. -/
theorem eventual_log_bound_of_exp_card_bounds
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ A : Finset ℕ, (A.card : ℝ) ≤ C * Real.exp (ε * (sumPrimeCount A : ℝ))) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card →
      (k : ℝ) * Real.log (A.card : ℝ) ≤ (sumPrimeCount A : ℝ) := by
  intro k
  have hk : 0 < (k : ℝ) + 1 := by positivity
  obtain ⟨C, hC, hbound⟩ := h ((k : ℝ) + 1)⁻¹ (inv_pos.mpr hk)
  have hloglim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp hloglim) (((k : ℝ) + 1) * Real.log C))
  refine ⟨max N 1, ?_⟩
  intro A hA
  have hone : 1 ≤ A.card := (le_max_right N 1).trans hA
  have hpos : 0 < (A.card : ℝ) := by
    exact_mod_cast (show 0 < A.card by omega)
  have hlogbound : Real.log (A.card : ℝ) ≤
      Real.log C + (sumPrimeCount A : ℝ) / ((k : ℝ) + 1) := by
    have := Real.log_le_log hpos (hbound A)
    simpa only [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp,
      inv_mul_eq_div] using this
  have hcount : (Real.log (A.card : ℝ) - Real.log C) * ((k : ℝ) + 1) ≤
      (sumPrimeCount A : ℝ) :=
    (le_div_iff₀ hk).mp (by linarith)
  have habsorb := hN A.card ((le_max_left N 1).trans hA)
  nlinarith

section UniversalBound

variable (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest
      {m : ℕ | ∀ A : Finset ℕ, A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n))

include hf

lemma monotone_of_isGreatest : Monotone f := by
  rw [eq_canonicalMin_of_isGreatest f hf]
  exact canonicalMin_mono

/-- The same exact reduction for any function with the universal-bound property.
That property is inline, so an external definition can simply be unfolded. -/
theorem tendsto_ratio_iff_eventual_log_bound :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card →
        (k : ℝ) * Real.log (A.card : ℝ) ≤ (sumPrimeCount A : ℝ) := by
  rw [eq_canonicalMin_of_isGreatest f hf]
  exact tendsto_canonicalMin_ratio_iff

/-- Sufficient criterion for the desired divergence: cardinal bounds with every
positive exponential rate. No such bounds are asserted by this file. -/
theorem tendsto_ratio_of_exp_card_bounds
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ A : Finset ℕ, (A.card : ℝ) ≤ C * Real.exp (ε * (sumPrimeCount A : ℝ))) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop :=
  (tendsto_ratio_iff_eventual_log_bound f hf).mpr
    (eventual_log_bound_of_exp_card_bounds h)

end UniversalBound

end Erdos126Aux
