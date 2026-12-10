import Submission.PolynomialCongruences
import Submission.LinearCase

/-!
# A conditional criterion for the polynomial divisor-sum limit

The hypotheses concerning harmonic root sums, overlap, and the balanced-divisor
limit are explicit. This file does not prove those hypotheses for all irreducible
polynomials and does not import either conjecture declaration.
-/

open Filter Finset
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975.Reduction

open DivisorReduction

/-- The `toNat` root count can acquire roots only in the exceptional initial segment. -/
theorem prefixRootCount_toNat_le (f : Polynomial ℤ) (n₀ q : ℕ)
    (hf : ∀ n : ℕ, n₀ ≤ n → 0 < f.eval (n : ℤ)) :
    prefixRootCount (fun n => (f.eval (n : ℤ)).toNat) q ≤
      PolynomialCongruences.rootCount f q + n₀ := by
  let s := (range q).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)
  have hsub : ((range q).filter fun n : ℕ => q ∣ (f.eval (n : ℤ)).toNat) ⊆
      s ∪ range n₀ := by
    intro n hn
    obtain ⟨hnq, hnd⟩ := Finset.mem_filter.mp hn
    by_cases hn : n < n₀
    · exact Finset.mem_union_right s (Finset.mem_range.mpr hn)
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hnq, ?_⟩
      have hcast : (q : ℤ) ∣ ((f.eval (n : ℤ)).toNat : ℤ) := by exact_mod_cast hnd
      simpa only [Int.toNat_of_nonneg (hf n (by omega)).le] using hcast
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le s (range n₀)).trans_eq (by
      simp only [Finset.card_range, s, PolynomialCongruences.rootCount]))

/-- An exceptional prefix contributes at most `n₀ N` to the cumulative root count. -/
theorem rootSum_toNat_le (f : Polynomial ℤ) (n₀ N : ℕ)
    (hf : ∀ n : ℕ, n₀ ≤ n → 0 < f.eval (n : ℤ)) :
    rootSum (fun n => (f.eval (n : ℤ)).toNat) N ≤
      PolynomialCongruences.rootSum f N + (n₀ : ℝ) * N := by
  have hsum := Finset.sum_le_sum (fun q (_ : q ∈ Icc 1 N) =>
    prefixRootCount_toNat_le f n₀ q hf)
  have hn : (∑ q ∈ Icc 1 N, prefixRootCount (fun n => (f.eval (n : ℤ)).toNat) q) ≤
      (∑ q ∈ Icc 1 N, PolynomialCongruences.rootCount f q) + n₀ * N := by
    simpa [Finset.sum_add_distrib, mul_comm] using hsum
  unfold rootSum PolynomialCongruences.rootSum
  exact_mod_cast hn

/-- Positive-index sums are prefix sums of the one-step shifted sequence. -/
theorem tauSum_eq_shifted_prefix (v : ℕ → ℕ) (N : ℕ) :
    tauSum v N = LinearCase.prefixSum (fun n => v (n + 1)) N := by
  unfold tauSum LinearCase.prefixSum
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel_right, Nat.add_comm 1]

/-- Transfer the natural positive-index limit to the exact real-endpoint sum. -/
theorem divisorSum_limit_of_tauSum (v : ℕ → ℕ) (c : ℝ)
    (h : Tendsto (fun N : ℕ => tauSum v N / ((N : ℝ) * Real.log N))
      atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => LinearCase.divisorSum v x / (x * Real.log x))
      atTop (𝓝 c) := by
  apply LinearCase.divisorSum_limit_of_prefix
  apply LinearCase.prefix_limit_of_shift v 1
  simpa only [tauSum_eq_shifted_prefix] using h

/-- A sufficient criterion, with the remaining arithmetic limits kept as hypotheses. -/
theorem polynomialSum_exists_positive_limit_of_estimates
    (f : Polynomial ℤ) (K κ L : ℝ) (hκ : 0 < κ)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ))
    (hroot : ∀ᶠ N : ℕ in atTop, PolynomialCongruences.rootSum f N ≤ K * N)
    (hharmonic : Tendsto
      (fun N : ℕ => PolynomialCongruences.harmonicRootSum f N / Real.log N)
      atTop (𝓝 κ))
    (hoverlap : Tendsto (fun N : ℕ =>
      overlapSum (fun n => (f.eval (n : ℤ)).toNat) N / ((N : ℝ) * Real.log N))
      atTop (𝓝 0))
    (hmiddle : Tendsto (fun N : ℕ =>
      fixedMiddleSum (fun n => (f.eval (n : ℤ)).toNat) N / ((N : ℝ) * Real.log N))
      atTop (𝓝 L)) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x : ℝ => LinearCase.polynomialSum f x / (x * Real.log x)) atTop (𝓝 c) := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hpos
  have hroot' : ∀ᶠ N : ℕ in atTop,
      rootSum (fun n => (f.eval (n : ℤ)).toNat) N ≤ (K + n₀) * N := by
    filter_upwards [hroot] with N hN
    have ht := rootSum_toNat_le f n₀ N hn₀
    nlinarith
  have hsmall := PolynomialCongruences.smallSum_tendsto_of_root_sums
    f K κ hpos hroot hharmonic
  obtain ⟨c, hc, hlimit⟩ :=
    (exists_positive_limit_iff_fixed _ (K + n₀) κ hκ hroot' hsmall hoverlap).mpr
      ⟨L, hmiddle⟩
  exact ⟨c, hc, divisorSum_limit_of_tauSum _ c hlimit⟩

end Erdos975.Reduction
