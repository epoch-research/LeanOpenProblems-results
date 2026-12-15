import Submission.Maynard.SixthRecurrence
import Submission.Maynard.DoubleRecurrence
import Submission.Maynard.PintzReduction

/-!
# A closed quantitative support for normalized consecutive gaps

A point belongs to the quantitative support when every neighborhood contains
at least `c N / (1+log N)^K` normalized consecutive-gap indices up to `N` on
a cofinal set of scales.  The same positive constant `c` and exponent `K`
are used for all points and all neighborhoods; the cofinal scales may vary.
This support is closed, consists of genuine finite gap limits, and contains
zero.  These statements use no admitted declaration of the specification.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

set_option maxRecDepth 32768

namespace Maynard.SixthSupport

open Maynard.SixthRecurrence Maynard.QuantitativeCount
open Maynard.SixthQuantitative GPY.ScaleBounds

/-- A universal fraction of the quantitative bounded-gap constant. -/
noncomputable def supportConstant : ℝ := countConstant / (8 * 395 * 1411)

theorem supportConstant_pos : 0 < supportConstant := by
  unfold supportConstant
  exact div_pos countConstant_pos (by norm_num)

/-- All indices up to `N` whose exact normalized gap lies in the open
`ε`-neighborhood of `C`. -/
noncomputable def neighborhoodHits (N : ℕ) (C ε : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 N).filter (fun m => |Erdos5.normalizedGap m - C| < ε)

/-- The fixed-exponent, fixed-constant quantitative support. -/
def quantitativeGapSet : Set ℝ :=
  {C | ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
    supportConstant * (N : ℝ) / logScale N ^ countExponent 395 ≤
      ((neighborhoodHits N C ε).card : ℝ)}

/-- Nearby centers and smaller radii give inclusion of the index hit sets. -/
theorem neighborhoodHits_mono_center (N : ℕ) {C D ε r : ℝ}
    (hDC : |D - C| < r) :
    neighborhoodHits N D ε ⊆ neighborhoodHits N C (ε + r) := by
  classical
  intro m hm
  have hm' : m ∈ Finset.Icc 0 N ∧ |Erdos5.normalizedGap m - D| < ε := by
    simpa only [neighborhoodHits, Finset.mem_filter] using hm
  have htri := abs_sub_le (Erdos5.normalizedGap m) D C
  have hclose : |Erdos5.normalizedGap m - C| < ε + r := by linarith
  simpa only [neighborhoodHits, Finset.mem_filter] using ⟨hm'.1, hclose⟩

/-- The fixed-coefficient quantitative support is closed. -/
theorem isClosed_quantitativeGapSet : IsClosed quantitativeGapSet := by
  apply isClosed_of_closure_subset
  intro C hC ε hε
  obtain ⟨D, hD, hdist⟩ := (Metric.mem_closure_iff.mp hC) (ε / 2) (by linarith)
  have hDC : |D - C| < ε / 2 := by
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact hdist
  have hf := hD (ε / 2) (by linarith)
  apply hf.mono
  intro N hN
  have hsub := neighborhoodHits_mono_center N (ε := ε / 2) hDC
  have hcard : ((neighborhoodHits N D (ε / 2)).card : ℝ) ≤
      ((neighborhoodHits N C (ε / 2 + ε / 2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have he : ε / 2 + ε / 2 = ε := by ring
  rw [he] at hcard
  exact hN.trans hcard

/-- A quantitative neighborhood count yields actual cofinally many hits. -/
theorem frequently_neighborhood_hits {C ε : ℝ} (_hε : 0 < ε)
    (hfreq : ∃ᶠ N : ℕ in atTop,
      supportConstant * (N : ℝ) / logScale N ^ countExponent 395 ≤
        ((neighborhoodHits N C ε).card : ℝ)) :
    ∃ᶠ m : ℕ in atTop, |Erdos5.normalizedGap m - C| < ε := by
  have hgrowth : Tendsto (fun N : ℕ => supportConstant *
      ((N : ℝ) / logScale N ^ countExponent 395)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop supportConstant_pos
      (tendsto_index_div_logScale_pow (countExponent 395))
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, hcount, hlarge⟩ :=
    (hfreq.and_eventually (hgrowth.eventually_gt_atTop (M : ℝ))).exists
  have hgt : (M : ℝ) < ((neighborhoodHits N C ε).card : ℝ) := by
    have he : supportConstant * ((N : ℝ) / logScale N ^ countExponent 395) =
        supportConstant * (N : ℝ) / logScale N ^ countExponent 395 := by ring
    rw [he] at hlarge
    exact hlarge.trans_le hcount
  by_contra hnone
  push Not at hnone
  have hsub : neighborhoodHits N C ε ⊆ Finset.range M := by
    intro m hm
    have hm' : m ∈ Finset.Icc 0 N ∧ |Erdos5.normalizedGap m - C| < ε := by
      simpa only [neighborhoodHits, Finset.mem_filter] using hm
    apply Finset.mem_range.mpr
    by_contra hnot
    exact (not_lt_of_ge (hnone m (by omega))) hm'.2
  have hcard : (neighborhoodHits N C ε).card ≤ M := by
    simpa using Finset.card_le_card hsub
  have hcardR : ((neighborhoodHits N C ε).card : ℝ) ≤ M := by exact_mod_cast hcard
  linarith

/-- Every point of the quantitative support is a limit point in the exact
specification normalization. -/
theorem quantitativeGapSet_subset_limitPointSet :
    quantitativeGapSet ⊆ Erdos5.limitPointSet := by
  intro C hC
  change MapClusterPt C atTop Erdos5.normalizedGap
  apply mapClusterPt_iff_frequently.mpr
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hf := frequently_neighborhood_hits hε (hC ε hε)
  exact hf.mono (fun m hm => hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hm))

/-- The quantitative recurring bounded gap gives zero in the support. -/
theorem zero_mem_quantitativeGapSet : (0 : ℝ) ∈ quantitativeGapSet := by
  obtain ⟨d, hdpos, hdsize, hddiv, hcount, hseq⟩ :=
    Maynard.DoubleRecurrence.exists_quantitatively_recurring_double_multiple 1 (by norm_num)
  intro ε hε
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun m : ℕ => (d : ℝ) / Real.log (m : ℝ)) atTop (𝓝 0) :=
    hlog.const_div_atTop (d : ℝ)
  have hnear : ∀ᶠ m : ℕ in atTop, |(d : ℝ) / Real.log (m : ℝ)| < ε := by
    have h := hzero.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using h
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hnear
  let c : ℝ := countConstant / (4 * 395 * 1411)
  have hc : 0 < c := by dsimp [c]; exact div_pos countConstant_pos (by norm_num)
  have hgrowth : Tendsto (fun N : ℕ => c *
      ((N : ℝ) / logScale N ^ countExponent 395)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc (tendsto_index_div_logScale_pow (countExponent 395))
  have hbig := hgrowth.eventually_ge_atTop (2 * (M : ℝ))
  apply (hcount.and_eventually hbig).mono
  intro N hN
  have hsub : exactGapIndices d N ⊆ neighborhoodHits N 0 ε ∪ Finset.range M := by
    intro m hm
    have hm' : m ∈ Finset.Icc 0 N ∧ primeGap m = d := by
      simpa only [exactGapIndices, Finset.mem_filter] using hm
    by_cases hmM : m < M
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr hmM))
    · have hnear' := hM m (by omega)
      have hhit : |Erdos5.normalizedGap m - 0| < ε := by
        simp only [sub_zero, Erdos5.normalizedGap, hm'.2]
        exact hnear'
      have hmem : m ∈ neighborhoodHits N 0 ε := by
        simpa only [neighborhoodHits, Finset.mem_filter] using ⟨hm'.1, hhit⟩
      exact Finset.mem_union.mpr (Or.inl hmem)
  have hcard : (exactGapIndices d N).card ≤ (neighborhoodHits N 0 ε).card + M := by
    calc
      _ ≤ (neighborhoodHits N 0 ε ∪ Finset.range M).card := Finset.card_le_card hsub
      _ ≤ (neighborhoodHits N 0 ε).card + (Finset.range M).card := Finset.card_union_le _ _
      _ = _ := by simp
  have hcardR : ((exactGapIndices d N).card : ℝ) ≤
      ((neighborhoodHits N 0 ε).card : ℝ) + M := by exact_mod_cast hcard
  have heq : c * ((N : ℝ) / logScale N ^ countExponent 395) =
      2 * (supportConstant * (N : ℝ) / logScale N ^ countExponent 395) := by
    dsimp [c, supportConstant]
    ring
  have hcount' := hN.1
  have hbig' := hN.2
  change c * (N : ℝ) / logScale N ^ countExponent 395 ≤ _ at hcount'
  rw [heq] at hbig'
  have heq' : c * (N : ℝ) / logScale N ^ countExponent 395 =
      2 * (supportConstant * (N : ℝ) / logScale N ^ countExponent 395) := by
    dsimp [c, supportConstant]
    ring
  rw [heq'] at hcount'
  linarith

#print axioms supportConstant_pos
#print axioms isClosed_quantitativeGapSet
#print axioms frequently_neighborhood_hits
#print axioms quantitativeGapSet_subset_limitPointSet
#print axioms zero_mem_quantitativeGapSet

end Maynard.SixthSupport
