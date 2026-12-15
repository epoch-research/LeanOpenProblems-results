import Submission.GPY.ProductVariation
import Submission.GPY.PrimeMertens

/-!
# Summing local Euler-factor variations

An elementary Mertens bound controls the prime sum of `log p/p`, and the
reciprocal-square tail is at most `1/T`.  Together they give a quantitative
finite-sum estimate for local factors, uniformly over the finite prime set.
No prime number theorem or zero-free region is used.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators
set_option maxHeartbeats 5000000
namespace GPY.PrimeVariationSums
open GPY.PrimeMertens

/-- Any finite set of primes at most `T` has logarithmic reciprocal sum at
most `log T + C`, with an absolute constant. -/
theorem prime_log_reciprocal_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ), 2 ≤ T → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≤ T) →
      (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (T : ℝ) + C := by
  obtain ⟨C, hC, hM⟩ := primeMertensEstimate
  refine ⟨C, hC, ?_⟩
  intro T hT P hP
  have hsub : P ⊆ (Finset.Icc 1 T).filter Nat.Prime := by
    intro p hp
    obtain ⟨hprime, hpT⟩ := hP p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, hpT⟩, hprime⟩
  have hsum : (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ primeMertensPartial T := by
    unfold primeMertensPartial
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp hnot
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hbound := (abs_le.mp (hM hT)).2
  linarith

/-- A finite reciprocal-square tail beyond a positive cutoff is at most
`1/T`, even if its upper endpoint is arbitrary. -/
theorem finite_square_tail_le_reciprocal (T : ℕ) (hT : 0 < T) (P : Finset ℕ)
    (hP : ∀ n ∈ P, T < n) :
    (∑ n ∈ P, (1 / (n : ℝ)) ^ 2) ≤ 1 / (T : ℝ) := by
  classical
  let N := max T (P.sup id)
  have hsub : P ⊆ Finset.Ioc T N := by
    intro n hn
    have hnN : n ≤ N := le_trans (Finset.le_sup (f := id) hn) (le_max_right _ _)
    exact Finset.mem_Ioc.mpr ⟨hP n hn, hnN⟩
  have hTN : T ≤ N := le_max_left T (P.sup id)
  have hbound := sum_Ioc_inv_sq_le_sub (α := ℝ) (show T ≠ 0 by omega) hTN
  have hNN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ n ∈ Finset.Ioc T N, (1 / (n : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn hnot
      exact sq_nonneg _
    _ ≤ (T : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      simpa only [one_div, inv_pow] using hbound
    _ ≤ 1 / (T : ℝ) := by rw [one_div]; linarith

/-- Sum of nonnegative local errors with an `A log(p)/p` bound below `T`
and a `B/p²` bound above `T`.  Nonprimes contribute zero. -/
theorem sum_local_variation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ), 2 ≤ T → ∀ (P : Finset ℕ) (d : ℕ → ℝ) (A B : ℝ),
      0 ≤ A → 0 ≤ B → (∀ p ∈ P, 0 ≤ d p) →
      (∀ p ∈ P, ¬ p.Prime → d p = 0) →
      (∀ p ∈ P, p.Prime → p ≤ T → d p ≤ A * (Real.log (p : ℝ) / (p : ℝ))) →
      (∀ p ∈ P, p.Prime → T < p → d p ≤ B * (1 / (p : ℝ)) ^ 2) →
      (∑ p ∈ P, d p) ≤ A * (Real.log (T : ℝ) + C) + B / (T : ℝ) := by
  classical
  obtain ⟨C, hC, hsmallSum⟩ := prime_log_reciprocal_sum_le
  refine ⟨C, hC, ?_⟩
  intro T hT P d A B hA hB hd hnon hsmall hlarge
  let Q := P.filter Nat.Prime
  let Qs := Q.filter (fun p => p ≤ T)
  let Ql := Q.filter (fun p => T < p)
  have hfilter : (∑ p ∈ P, d p) = ∑ p ∈ Q, d p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hprime : p.Prime
    · simp [hprime]
    · simp [hprime, hnon p hp hprime]
  have hsplit : (∑ p ∈ Q, d p) = (∑ p ∈ Qs, d p) + ∑ p ∈ Ql, d p := by
    have h := (Finset.sum_filter_add_sum_filter_not Q (fun p => p ≤ T) d).symm
    simpa only [Qs, Ql, not_le] using h
  have hs : (∑ p ∈ Qs, d p) ≤ A * (Real.log (T : ℝ) + C) := by
    calc
      _ ≤ ∑ p ∈ Qs, A * (Real.log (p : ℝ) / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpQ := Finset.mem_filter.mp hp'.1
        exact hsmall p hpQ.1 hpQ.2 hp'.2
      _ = A * ∑ p ∈ Qs, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ A * (Real.log (T : ℝ) + C) := by
        apply mul_le_mul_of_nonneg_left (hsmallSum T hT Qs ?_) hA
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact ⟨(Finset.mem_filter.mp hp'.1).2, hp'.2⟩
  have hl : (∑ p ∈ Ql, d p) ≤ B / (T : ℝ) := by
    calc
      _ ≤ ∑ p ∈ Ql, B * (1 / (p : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpQ := Finset.mem_filter.mp hp'.1
        exact hlarge p hpQ.1 hpQ.2 hp'.2
      _ = B * ∑ p ∈ Ql, (1 / (p : ℝ)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ B * (1 / (T : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (finite_square_tail_le_reciprocal T (by omega) Ql ?_) hB
        intro p hp
        exact (Finset.mem_filter.mp hp).2
      _ = _ := by ring
  rw [hfilter, hsplit]
  exact add_le_add hs hl

#print axioms prime_log_reciprocal_sum_le
#print axioms finite_square_tail_le_reciprocal
#print axioms sum_local_variation_le
end GPY.PrimeVariationSums
