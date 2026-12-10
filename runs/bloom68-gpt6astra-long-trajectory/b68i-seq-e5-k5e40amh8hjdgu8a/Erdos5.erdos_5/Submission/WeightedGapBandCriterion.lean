import FormalConjecturesUtil
import Submission.WeightedPrimeClusters
import Submission.PrimeLogNormalization
import Submission.GapBandCriterion

/-!
# From finite weighted prime clusters to the exact normalized-gap conjecture

This file supplies the formal last step for a two-cluster analytic argument.
A witness consists of nonnegative finite weights, two ordered offset windows,
coverage of every intervening prime, a strict moment inequality, and explicit
logarithmic window bounds. Its existence is a hypothesis, not an established
prime-distribution theorem. The conclusion uses the original `log n`
normalization and strictly increasing prime indices.
-/

set_option autoImplicit false

open Filter Real
open scoped Topology BigOperators

namespace WeightedGapBandCriterion

/-- A finite arithmetic certificate that is strong enough to force a normalized
gap in `(a,b)` beyond prime index `N`. No such certificates are postulated as axioms. -/
structure BandWitness (a b : ℚ) (N : ℕ) where
  rows : Finset ℕ
  weight : ℕ → ℝ
  leftOffsets : Finset ℕ
  rightOffsets : Finset ℕ
  lower : ℕ
  leftUpper : ℕ
  rightLower : ℕ
  upper : ℕ
  weight_nonneg : ∀ n ∈ rows, 0 ≤ weight n
  left_mem : leftOffsets ⊆ Finset.Icc lower leftUpper
  right_mem : rightOffsets ⊆ Finset.Icc rightLower upper
  separated : leftUpper < rightLower
  covers : ∀ n ∈ rows, 0 < weight n →
    WeightedPrimeClusters.CoversPrimes n lower upper (leftOffsets ∪ rightOffsets)
  moment :
    (∑ n ∈ rows, weight n) *
      (∑ n ∈ rows, weight n *
        ((WeightedPrimeClusters.primeOccupancy leftOffsets n : ℝ) ^ 2 +
          (WeightedPrimeClusters.primeOccupancy rightOffsets n : ℝ) ^ 2)) <
    (∑ n ∈ rows, weight n *
      ((WeightedPrimeClusters.primeOccupancy leftOffsets n : ℝ) +
        (WeightedPrimeClusters.primeOccupancy rightOffsets n : ℝ))) ^ 2
  geometry : ∀ n ∈ rows, 0 < weight n →
    Nat.nth Nat.Prime N ≤ n + lower ∧
      (a : ℝ) * log ((n + upper : ℕ) : ℝ) < ((rightLower - leftUpper : ℕ) : ℝ) ∧
      ((upper - lower : ℕ) : ℝ) < (b : ℝ) * log ((n + lower : ℕ) : ℝ)

/-- The certificate forces a globally indexed prime gap, not merely a gap
between two primes selected from a filtered set. -/
theorem BandWitness.gap_in_prime_log_band
    {a b : ℚ} {N : ℕ} (W : BandWitness a b N) (ha : 0 ≤ a) (hab : a < b) :
    ∃ k : ℕ, N ≤ k ∧
      (a : ℝ) < (primeGap k : ℝ) / log (Nat.nth Nat.Prime k : ℝ) ∧
      (primeGap k : ℝ) / log (Nat.nth Nat.Prime k : ℝ) < (b : ℝ) := by
  obtain ⟨n, hn, hwn, k, hpk, hqk, hlo, hhi⟩ :=
    WeightedPrimeClusters.exists_primeGap_in_window_of_moment W.rows W.weight
      W.leftOffsets W.rightOffsets W.lower W.leftUpper W.rightLower W.upper
      W.weight_nonneg W.left_mem W.right_mem W.separated W.covers W.moment
  obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hpk
  obtain ⟨y, hy, hqy⟩ := Finset.mem_image.mp hqk
  have hx' := Finset.mem_Icc.mp (W.left_mem hx)
  have hy' := Finset.mem_Icc.mp (W.right_mem hy)
  have hsep := W.separated
  have hpL : n + W.lower ≤ Nat.nth Nat.Prime k := by omega
  have hpU : Nat.nth Nat.Prime k ≤ n + W.upper := by omega
  obtain ⟨hindex, hlower, hupper⟩ := W.geometry n hn hwn
  have hN : N ≤ k :=
    (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp (hindex.trans hpL)
  have hstart : 0 < ((n + W.lower : ℕ) : ℝ) := by
    have htwo := (Nat.prime_nth_prime N).two_le
    exact_mod_cast (show 0 < n + W.lower by omega)
  have hp : 0 < (Nat.nth Nat.Prime k : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime k).pos
  have hlogL : log ((n + W.lower : ℕ) : ℝ) ≤ log (Nat.nth Nat.Prime k : ℝ) :=
    log_le_log hstart (by exact_mod_cast hpL)
  have hlogU : log (Nat.nth Nat.Prime k : ℝ) ≤ log ((n + W.upper : ℕ) : ℝ) :=
    log_le_log hp (by exact_mod_cast hpU)
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (0 : ℝ) ≤ b := by exact_mod_cast ha.trans hab.le
  refine ⟨k, hN, ?_, ?_⟩
  · apply (lt_div_iff₀ (PrimeLogNormalization.log_nth_prime_pos k)).mpr
    exact ((mul_le_mul_of_nonneg_left hlogU haR).trans_lt hlower).trans_le
      (by exact_mod_cast hlo)
  · apply (div_lt_iff₀ (PrimeLogNormalization.log_nth_prime_pos k)).mpr
    exact ((show (primeGap k : ℝ) ≤ ((W.upper - W.lower : ℕ) : ℝ) by
      exact_mod_cast hhi).trans_lt hupper).trans_le
      (mul_le_mul_of_nonneg_left hlogL hbR)

/-- Producing these finite certificates for every positive rational band and
arbitrarily late prime indices suffices for the exact all-real limit assertion.
The existence of the certificates remains the arithmetic hypothesis. -/
theorem all_nonnegative_limits_of_band_witnesses
    (h : ∀ a b : ℚ, 0 ≤ a → a < b → ∀ N : ℕ, Nonempty (BandWitness a b N)) :
    PrimeGapBandCriterion.AllNonnegativeLimits
      (fun n => (primeGap n : ℝ) / log (n : ℝ)) := by
  have hbands : PrimeGapBandCriterion.RationalBands
      (fun n => (primeGap n : ℝ) / log (Nat.nth Nat.Prime n : ℝ)) := by
    intro a b ha hab N
    obtain ⟨W⟩ := h a b ha hab N
    exact W.gap_in_prime_log_band ha hab
  have hlimits :=
    (PrimeGapBandCriterion.allNonnegativeLimits_iff_rationalBands _).mpr hbands
  intro C hC
  obtain ⟨n, hn, ht⟩ := hlimits C hC
  exact ⟨n, hn, (PrimeLogNormalization.tendsto_primeGap_div_log_iff_of_strictMono hn).mpr ht⟩


end WeightedGapBandCriterion
