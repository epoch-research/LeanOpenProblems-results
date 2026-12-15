import Submission.Maynard.SixthInterval
import Submission.Maynard.ZeroQuantitative
import Submission.Maynard.DoubleRecurrence
import Submission.Maynard.ParityPolignac

/-!
# Consolidated exact consequences

These declarations spell out the specification's `primeGap n / log n`
normalization and the certified logarithmic exponent.  The positive
constants and interval endpoint are noncomputable.  This file does not
assert the full all-nonnegative-`C` specification.
-/

open Filter Finset Set Real Classical
open scoped Topology

set_option maxRecDepth 32768

namespace Maynard.ExactResults

/-- A positive initial interval consists of exact normalized consecutive-gap
limits.  Moreover, every neighborhood of every point in the same interval
has the displayed universal logarithmic-power count on cofinal scales. -/
theorem quantitative_initial_interval_and_subsequences :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ C : ℝ, 0 ≤ C → C ≤ c →
        (∃ n : ℕ → ℕ, StrictMono n ∧
          Tendsto (fun i => (primeGap (n i) : ℝ) / Real.log (n i : ℝ)) atTop (𝓝 C)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
          A * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ (8692 + 2 ^ 1580 : ℕ) ≤
            (((Finset.Icc 0 N).filter (fun m =>
              |(primeGap m : ℝ) / Real.log (m : ℝ) - C| < ε)).card : ℝ) := by
  obtain ⟨c, hc, hcw, hsubset⟩ := Maynard.SixthInterval.quantitative_initial_interval
  refine ⟨c, Maynard.SixthSupport.supportConstant, hc,
    Maynard.SixthSupport.supportConstant_pos, ?_⟩
  intro C hC hCc
  have hmem := hsubset ⟨hC, hCc⟩
  have hcluster : MapClusterPt C atTop Erdos5.normalizedGap :=
    Maynard.SixthSupport.quantitativeGapSet_subset_limitPointSet hmem
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  constructor
  · exact ⟨n, hn, by simpa only [Function.comp_def, Erdos5.normalizedGap] using hlim⟩
  · intro ε hε
    have hf := hmem ε hε
    apply hf.mono
    intro N hN
    have hcard : (Maynard.SixthSupport.neighborhoodHits N C ε).card =
        ((Finset.Icc 0 N).filter (fun m =>
          |(primeGap m : ℝ) / Real.log (m : ℝ) - C| < ε)).card := by
      congr 1
    rw [hcard] at hN
    simpa only [GPY.ScaleBounds.logScale, Maynard.SixthQuantitative.exponent_395] using hN

/-- Near zero, a universal logarithmic-power lower count holds on every
sufficiently large scale, not only on a cofinal set of scales. -/
theorem eventual_quantitative_near_zero :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      A * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ (8692 + 2 ^ 1580 : ℕ) ≤
        (((Finset.Icc 0 N).filter (fun m =>
          |(primeGap m : ℝ) / Real.log (m : ℝ)| < ε)).card : ℝ) := by
  refine ⟨Maynard.SixthQuantitative.countConstant / (8 * 395),
    div_pos Maynard.SixthQuantitative.countConstant_pos (by norm_num), ?_⟩
  intro ε hε
  have h := Maynard.ZeroQuantitative.eventually_many_near_zero ε hε
  simpa only [Maynard.SixthSupport.neighborhoodHits, Erdos5.normalizedGap, sub_zero,
    GPY.ScaleBounds.logScale, Maynard.SixthQuantitative.exponent_395] using h

/-- Quantitative consecutive entries of each fixed admissible tuple, with
all counting predicates and the exponent explicitly displayed. -/
theorem quantitative_fixed_tuples :
    ∃ b : ℝ, 0 < b ∧ ∀ S : Finset ℕ, S.card = 395 → GPY.SelbergBridge.Admissible S →
      ∀ᶠ X : ℕ in atTop,
        b * (X : ℝ) / (1 + Real.log ((3 * X : ℕ) : ℝ)) ^ (8692 + 2 ^ 1580 : ℕ) ≤
          (((Finset.Ioc X (2 * X)).filter (fun n =>
            ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
              ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime)).card : ℝ) := by
  refine ⟨Maynard.SixthQuantitative.countConstant,
    Maynard.SixthQuantitative.countConstant_pos, ?_⟩
  intro S hcard hadm
  have h := Maynard.SixthQuantitative.eventually_fixed_set_count S hcard hadm
  apply h.mono
  intro X hX
  have hc : (Maynard.SixthQuantitative.setConsecutiveBases S X).card =
      ((Finset.Ioc X (2 * X)).filter (fun n =>
        ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
          ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime)).card := by
    congr 1
  rw [hc] at hX
  simpa only [GPY.ScaleBounds.logScale, Maynard.SixthQuantitative.exponent_395] using hX

/-- Uniform quantitative count of small actual gaps divisible by twice each
fixed positive modulus. -/
theorem eventual_bounded_double_count :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, 0 < q → ∀ᶠ Y : ℕ in atTop,
      A * (Y : ℝ) / (1 + Real.log (Y : ℝ)) ^ (8692 + 2 ^ 1580 : ℕ) ≤
        (((Finset.Icc 0 Y).filter (fun m =>
          (2 * q) ∣ primeGap m ∧ primeGap m ≤ 2822 * q)).card : ℝ) := by
  refine ⟨Maynard.SixthQuantitative.countConstant / (4 * 395),
    div_pos Maynard.SixthQuantitative.countConstant_pos (by norm_num), ?_⟩
  intro q hq
  have h := Maynard.DoubleGapIndices.eventually_bounded_divisible_gap_count q hq
  apply h.mono
  intro Y hY
  have hc : (Maynard.SixthGapIndices.selectedGapIndices (2 * q) (2822 * q) Y).card =
      ((Finset.Icc 0 Y).filter (fun m =>
        (2 * q) ∣ primeGap m ∧ primeGap m ≤ 2822 * q)).card := by
    congr 1
  rw [hc] at hY
  simpa only [GPY.ScaleBounds.logScale, Maynard.SixthQuantitative.exponent_395] using hY

/-- The same kind of lower count near zero, still retaining boundedness and
prescribed divisibility.  The threshold may depend on the modulus and radius. -/
theorem eventual_bounded_double_near_zero :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
      A * (Y : ℝ) / (1 + Real.log (Y : ℝ)) ^ (8692 + 2 ^ 1580 : ℕ) ≤
        (((Finset.Icc 0 Y).filter (fun m =>
          (2 * q) ∣ primeGap m ∧ primeGap m ≤ 2822 * q ∧
            |(primeGap m : ℝ) / Real.log (m : ℝ)| < ε)).card : ℝ) := by
  refine ⟨Maynard.SixthQuantitative.countConstant / (8 * 395),
    div_pos Maynard.SixthQuantitative.countConstant_pos (by norm_num), ?_⟩
  intro q hq ε hε
  have h := Maynard.ZeroQuantitative.eventually_many_bounded_double_near_zero q hq ε hε
  apply h.mono
  intro Y hY
  have hc : (Maynard.ZeroQuantitative.boundedNeighborhoodHits (2 * q) (2822 * q) Y ε).card =
      ((Finset.Icc 0 Y).filter (fun m =>
        (2 * q) ∣ primeGap m ∧ primeGap m ≤ 2822 * q ∧
          |(primeGap m : ℝ) / Real.log (m : ℝ)| < ε)).card := by
    congr 1
    unfold Maynard.ZeroQuantitative.boundedNeighborhoodHits
      Maynard.SixthGapIndices.selectedGapIndices
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro m hm
    simp only [Erdos5.normalizedGap, and_assoc]
  rw [hc] at hY
  simpa only [GPY.ScaleBounds.logScale, Maynard.SixthQuantitative.exponent_395] using hY

/-- For each fixed modulus, one fixed bounded even multiple occurs
quantitatively often on cofinal scales. -/
theorem quantitative_recurring_double :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, 0 < q →
      ∃ d : ℕ, 0 < d ∧ d ≤ 2822 * q ∧ (2 * q) ∣ d ∧
        (∃ᶠ Y : ℕ in atTop,
          A * (Y : ℝ) / (1 + Real.log (Y : ℝ)) ^ (8692 + 2 ^ 1580 : ℕ) ≤
            (((Finset.Icc 0 Y).filter (fun m => primeGap m = d)).card : ℝ)) ∧
        ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d := by
  refine ⟨Maynard.SixthQuantitative.countConstant / (4 * 395 * 1411),
    div_pos Maynard.SixthQuantitative.countConstant_pos (by norm_num), ?_⟩
  intro q hq
  obtain ⟨d, hd, hbd, hdiv, hfreq, n, hn, hnval⟩ :=
    Maynard.DoubleRecurrence.exists_quantitatively_recurring_double_multiple q hq
  refine ⟨d, hd, hbd, hdiv, ?_, n, hn, hnval⟩
  apply hfreq.mono
  intro Y hY
  have hc : (Maynard.SixthRecurrence.exactGapIndices d Y).card =
      ((Finset.Icc 0 Y).filter (fun m => primeGap m = d)).card := by congr 1
  rw [hc] at hY
  simpa only [GPY.ScaleBounds.logScale, Maynard.SixthQuantitative.exponent_395] using hY

/-- Positive density of distinct recurring consecutive gaps divisible by
`2q`, stated entirely in terms of `primeGap`. -/
theorem double_polignac_value_density (q : ℕ) (hq : 0 < q) :
    ∀ᶠ X : ℕ in atTop,
      (1 : ℝ) / (4223 * (q : ℝ)) ≤
        (((Finset.Icc 0 X).filter (fun d =>
          (2 * q) ∣ d ∧ 0 < d ∧ ∀ N : ℕ, ∃ m ≥ N, primeGap m = d)).card : ℝ) / (X : ℝ) := by
  have h := Maynard.ParityPolignac.doubleDivisible_positive_density_4223 q hq
  apply h.mono
  intro X hX
  have hc : Maynard.PolignacMultiples.divisibleCount (2 * q) X =
      ((Finset.Icc 0 X).filter (fun d =>
        (2 * q) ∣ d ∧ 0 < d ∧ ∀ N : ℕ, ∃ m ≥ N, primeGap m = d)).card := by
    unfold Maynard.PolignacMultiples.divisibleCount Maynard.NaturalDifferenceDensity.countUpTo
      Maynard.PolignacMultiples.divisibleSet Maynard.StrongPolignac.IsPolignac
    congr 1
    ext d
    simp
  rw [hc] at hX
  exact hX


#print axioms quantitative_fixed_tuples
#print axioms eventual_bounded_double_count
#print axioms eventual_bounded_double_near_zero
#print axioms quantitative_recurring_double
#print axioms double_polignac_value_density

#print axioms quantitative_initial_interval_and_subsequences
#print axioms eventual_quantitative_near_zero

end Maynard.ExactResults
