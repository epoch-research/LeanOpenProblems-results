import Submission.Maynard.SixthInterval
import Submission.Maynard.DoubleGapIndices

/-!
# Eventual logarithmic-power counts near zero

For a fixed modulus, the quantitative bounded-gap theorem holds at every
sufficiently large index scale.  Since every fixed bounded gap has normalized
size tending uniformly to zero, discarding finitely many early indices gives
an eventual lower count in every neighborhood of zero.  The conclusion
retains both the modulus and the explicit bound on the actual gap.
-/

open Filter Finset Set Real
open scoped Topology

namespace Maynard.ZeroQuantitative

open Maynard.SixthGapIndices Maynard.DoubleGapIndices Maynard.SixthSupport
open Maynard.SixthQuantitative Maynard.SixthRecurrence Maynard.QuantitativeCount
open GPY.ScaleBounds

/-- Selected bounded divisible gaps whose normalized value lies within `ε`
of zero. -/
noncomputable def boundedNeighborhoodHits (q B N : ℕ) (ε : ℝ) : Finset ℕ := by
  classical
  exact (selectedGapIndices q B N).filter (fun m => |Erdos5.normalizedGap m| < ε)

/-- A fixed bound on the actual gap forces its exact `log index`
normalization uniformly into every neighborhood of zero at late indices. -/
theorem eventually_bounded_gaps_near_zero (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, primeGap m ≤ B → |Erdos5.normalizedGap m| < ε := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun m : ℕ => (B : ℝ) / Real.log (m : ℝ)) atTop (𝓝 0) :=
    hlog.const_div_atTop (B : ℝ)
  have hnear : ∀ᶠ m : ℕ in atTop, (B : ℝ) / Real.log (m : ℝ) < ε :=
    hzero.eventually (Iio_mem_nhds hε)
  filter_upwards [hnear, hlog.eventually_gt_atTop 0] with m hnear' hlog' hgap
  have hgapR : (primeGap m : ℝ) ≤ B := by exact_mod_cast hgap
  have hnonneg : 0 ≤ Erdos5.normalizedGap m := by
    unfold Erdos5.normalizedGap
    exact div_nonneg (Nat.cast_nonneg _) hlog'.le
  rw [abs_of_nonneg hnonneg]
  change (primeGap m : ℝ) / Real.log (m : ℝ) < ε
  exact (div_le_div_of_nonneg_right hgapR hlog'.le).trans_lt hnear'

/-- For each fixed `q > 0` and `ε > 0`, every sufficiently large index bound
contains at least the displayed number of gaps divisible by `2q`, of actual
size at most `2822q`, and with normalized size within `ε` of zero.  The
constant and exponent are independent of `q` and `ε`. -/
theorem eventually_many_bounded_double_near_zero (q : ℕ) (hq : 0 < q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop,
      (countConstant / (8 * 395)) * (Y : ℝ) /
          logScale Y ^ countExponent 395 ≤
        ((boundedNeighborhoodHits (2 * q) (2822 * q) Y ε).card : ℝ) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (eventually_bounded_gaps_near_zero (2822 * q) ε hε)
  let c : ℝ := countConstant / (4 * 395)
  have hc : 0 < c := by dsimp [c]; exact div_pos countConstant_pos (by norm_num)
  have hgrowth : Tendsto (fun Y : ℕ => c *
      ((Y : ℝ) / logScale Y ^ countExponent 395)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc (tendsto_index_div_logScale_pow (countExponent 395))
  have hbig := hgrowth.eventually_ge_atTop (2 * (M : ℝ))
  filter_upwards [Maynard.DoubleGapIndices.eventually_bounded_divisible_gap_count q hq,
    hbig] with Y hcount hlarge
  have hsub : selectedGapIndices (2 * q) (2822 * q) Y ⊆
      boundedNeighborhoodHits (2 * q) (2822 * q) Y ε ∪ Finset.range M := by
    intro m hm
    have hm' : m ∈ Finset.Icc 0 Y ∧ (2 * q) ∣ primeGap m ∧
        primeGap m ≤ 2822 * q := by
      simpa only [selectedGapIndices, Finset.mem_filter] using hm
    by_cases hmM : m < M
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr hmM))
    · have hnear := hM m (by omega) hm'.2.2
      have hmem : m ∈ boundedNeighborhoodHits (2 * q) (2822 * q) Y ε := by
        simpa only [boundedNeighborhoodHits, Finset.mem_filter] using ⟨hm, hnear⟩
      exact Finset.mem_union.mpr (Or.inl hmem)
  have hcard : (selectedGapIndices (2 * q) (2822 * q) Y).card ≤
      (boundedNeighborhoodHits (2 * q) (2822 * q) Y ε).card + M := by
    calc
      _ ≤ (boundedNeighborhoodHits (2 * q) (2822 * q) Y ε ∪
          Finset.range M).card := Finset.card_le_card hsub
      _ ≤ (boundedNeighborhoodHits (2 * q) (2822 * q) Y ε).card +
          (Finset.range M).card := Finset.card_union_le _ _
      _ = _ := by simp
  have hcardR : ((selectedGapIndices (2 * q) (2822 * q) Y).card : ℝ) ≤
      ((boundedNeighborhoodHits (2 * q) (2822 * q) Y ε).card : ℝ) + M := by
    exact_mod_cast hcard
  have heq : c * ((Y : ℝ) / logScale Y ^ countExponent 395) =
      2 * ((countConstant / (8 * 395)) * (Y : ℝ) /
        logScale Y ^ countExponent 395) := by
    dsimp [c]
    ring
  rw [heq] at hlarge
  change c * (Y : ℝ) / logScale Y ^ countExponent 395 ≤ _ at hcount
  have heq' : c * (Y : ℝ) / logScale Y ^ countExponent 395 =
      2 * ((countConstant / (8 * 395)) * (Y : ℝ) /
        logScale Y ^ countExponent 395) := by
    dsimp [c]
    ring
  rw [heq'] at hcount
  linarith

/-- In particular the exact normalized consecutive-gap sequence has a
universal logarithmic-power lower count near zero at every sufficiently
large index scale. -/
theorem eventually_many_near_zero (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop,
      (countConstant / (8 * 395)) * (Y : ℝ) /
          logScale Y ^ countExponent 395 ≤
        ((neighborhoodHits Y 0 ε).card : ℝ) := by
  filter_upwards [eventually_many_bounded_double_near_zero 1 (by norm_num) ε hε] with Y hY
  have hsub : boundedNeighborhoodHits (2 * 1) (2822 * 1) Y ε ⊆
      neighborhoodHits Y 0 ε := by
    intro m hm
    have hm' : m ∈ selectedGapIndices (2 * 1) (2822 * 1) Y ∧
        |Erdos5.normalizedGap m| < ε := by
      simpa only [boundedNeighborhoodHits, Finset.mem_filter] using hm
    have hmI : m ∈ Finset.Icc 0 Y := (Finset.mem_filter.mp hm'.1).1
    simpa only [neighborhoodHits, Finset.mem_filter, sub_zero] using ⟨hmI, hm'.2⟩
  have hcard : ((boundedNeighborhoodHits (2 * 1) (2822 * 1) Y ε).card : ℝ) ≤
      ((neighborhoodHits Y 0 ε).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  exact hY.trans hcard

#print axioms eventually_bounded_gaps_near_zero
#print axioms eventually_many_bounded_double_near_zero
#print axioms eventually_many_near_zero

end Maynard.ZeroQuantitative
