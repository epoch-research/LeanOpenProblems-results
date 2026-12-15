import Submission.GPY.ScaleBounds
import Mathlib.Algebra.BigOperators.Module

/-!
# A harmonic summation-by-parts bound

For a nonnegative sequence whose prefixSum sums are at most `M n` on a range,
its reciprocal-weighted tail is at most `M (2 + log Q)`.  This elementary
lemma is useful when converting a primitive-character large-sieve mean into
a conductor-weighted mean.
-/

open Finset
open scoped BigOperators

namespace GPY.PrefixHarmonic

open GPY.ScaleBounds

/-- Prefix sums including zero. -/
noncomputable def prefixSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), a i

theorem prefix_nonneg (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    0 ≤ prefixSum a n := Finset.sum_nonneg (fun i hi => ha i)

/-- A uniform bound for the prefixSum average controls the reciprocal-weighted
tail, losing only an elementary logarithm. -/
theorem reciprocal_tail_le_prefix (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (J Q : ℕ) (hJ : 1 ≤ J) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ n ∈ Finset.Ioc J Q, prefixSum a n / (n : ℝ) ≤ M) :
    (∑ n ∈ Finset.Ioc J Q, a n / (n : ℝ)) ≤ M * (1 + logScale Q) := by
  classical
  by_cases hJQ : J < Q
  · let f : ℕ → ℝ := fun n => 1 / (n : ℝ)
    have hparts := Finset.sum_Ioc_by_parts f a (m := J) (n := Q) hJQ
    have hparts' : (∑ n ∈ Finset.Ioc J Q, a n / (n : ℝ)) =
        prefixSum a Q / (Q : ℝ) - f (J + 1) * prefixSum a J +
          ∑ n ∈ Finset.Ioc J (Q - 1),
            (f n - f (n + 1)) * prefixSum a n := by
      simp only [smul_eq_mul, prefixSum] at hparts ⊢
      convert hparts using 1
      · apply Finset.sum_congr rfl
        intro n hn
        dsimp [f]
        ring
      · have hs : (∑ n ∈ Finset.Ioc J (Q - 1),
            (f n - f (n + 1)) * ∑ i ∈ Finset.range (n + 1), a i) =
          -(∑ n ∈ Finset.Ioc J (Q - 1),
            (f (n + 1) - f n) * ∑ i ∈ Finset.range (n + 1), a i) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro n hn
          ring
        rw [hs]
        dsimp [f]
        ring
    have hfirst : prefixSum a Q / (Q : ℝ) ≤ M :=
      hM Q (Finset.mem_Ioc.mpr ⟨hJQ, le_rfl⟩)
    have hdrop : 0 ≤ f (J + 1) * prefixSum a J :=
      mul_nonneg (by dsimp [f]; positivity) (prefix_nonneg a ha J)
    have hpoint (n : ℕ) (hn : n ∈ Finset.Ioc J (Q - 1)) :
        (f n - f (n + 1)) * prefixSum a n ≤ M * (1 / (n : ℝ)) := by
      have hn' := Finset.mem_Ioc.mp hn
      have hnpos : 0 < n := by omega
      have hnQ : n ≤ Q := by omega
      have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
      have hns : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hprefix : prefixSum a n / (n : ℝ) ≤ M :=
        hM n (Finset.mem_Ioc.mpr ⟨hn'.1, hnQ⟩)
      have hdiv := div_le_div_of_nonneg_right hprefix hns.le
      have hmono : M / ((n : ℝ) + 1) ≤ M / (n : ℝ) :=
        div_le_div_of_nonneg_left hM0 hnr (by linarith)
      calc
        _ = (prefixSum a n / (n : ℝ)) / ((n : ℝ) + 1) := by
          dsimp [f]
          push_cast
          field_simp
          <;> ring
        _ ≤ M / ((n : ℝ) + 1) := hdiv
        _ ≤ M / (n : ℝ) := hmono
        _ = _ := by ring
    have hsub : Finset.Ioc J (Q - 1) ⊆ Finset.Icc 1 Q := by
      intro n hn
      have hh := Finset.mem_Ioc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hharm : (∑ n ∈ Finset.Icc 1 Q, 1 / (n : ℝ)) = (harmonic Q : ℝ) := by
      simp [harmonic_eq_sum_Icc, one_div]
    have hsum : (∑ n ∈ Finset.Ioc J (Q - 1),
        (f n - f (n + 1)) * prefixSum a n) ≤ M * logScale Q := by
      calc
        _ ≤ ∑ n ∈ Finset.Ioc J (Q - 1), M * (1 / (n : ℝ)) := Finset.sum_le_sum hpoint
        _ ≤ ∑ n ∈ Finset.Icc 1 Q, M * (1 / (n : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro n hn hnot
          positivity
        _ = M * (harmonic Q : ℝ) := by rw [← Finset.mul_sum, hharm]
        _ ≤ M * logScale Q :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Q) hM0
    rw [hparts']
    nlinarith
  · have hempty : Finset.Ioc J Q = ∅ := Finset.Ioc_eq_empty_of_le (Nat.le_of_not_gt hJQ)
    rw [hempty, Finset.sum_empty]
    have hL := logScale_ge_one Q
    positivity

#print axioms reciprocal_tail_le_prefix

end GPY.PrefixHarmonic
