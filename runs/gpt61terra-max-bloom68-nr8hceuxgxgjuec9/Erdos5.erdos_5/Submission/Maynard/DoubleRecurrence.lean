import Submission.Maynard.DoubleGapIndices
import Submission.Maynard.SixthRecurrence

/-!
# Quantitatively recurring small multiples of twice any modulus

The 395 prime shifts are all odd, so their differences are even.  Thus the
quantitative bounded-gap count can be split among only 1,411 multiples of
`2q` up to `2822q`.  One fixed multiple has the displayed lower occurrence
count on a cofinal set of index scales.  The scales need not be all
sufficiently large.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

set_option maxRecDepth 32768

namespace Maynard.DoubleRecurrence

open Maynard.SixthGapIndices Maynard.DoubleGapIndices Maynard.SixthRecurrence
open Maynard.SixthQuantitative Maynard.QuantitativeCount Maynard.ExplicitGap GPY.ScaleBounds

/-- Every selected gap is one of `2q*j`, `1 ≤ j ≤ 1411`. -/
theorem selected_card_le_sum_exact (q Y : ℕ) (hq : 0 < q) :
    (selectedGapIndices (2 * q) (2822 * q) Y).card ≤
      ∑ j ∈ Finset.Icc 1 1411, (exactGapIndices ((2 * q) * j) Y).card := by
  classical
  let D := Finset.Icc 1 1411
  let U := D.biUnion (fun j => exactGapIndices ((2 * q) * j) Y)
  have hsub : selectedGapIndices (2 * q) (2822 * q) Y ⊆ U := by
    intro m hm
    have hm' : m ∈ Finset.Icc 0 Y ∧ (2 * q) ∣ primeGap m ∧
        primeGap m ≤ 2822 * q := by
      simpa only [selectedGapIndices, Finset.mem_filter] using hm
    obtain ⟨j, hj⟩ := hm'.2.1
    have hgap : primeGap m = (2 * q) * j := hj
    have hjpos : 0 < j := by
      have hh := primeGap_pos m
      rw [hgap] at hh
      exact Nat.pos_of_mul_pos_left hh
    have hjle : j ≤ 1411 := by
      have hh : (2 * q) * j ≤ (2 * q) * 1411 := by
        calc
          _ = primeGap m := hgap.symm
          _ ≤ 2822 * q := hm'.2.2
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hh (by omega)
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_Icc.mpr ⟨hjpos, hjle⟩, ?_⟩
    simpa only [exactGapIndices, Finset.mem_filter] using ⟨hm'.1, hgap⟩
  calc
    _ ≤ U.card := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le

/-- At each sufficiently large index scale, some one of the 1,411 multiples
carries at least a `1/1411` share of the quantitative count. -/
theorem eventually_some_double_multiple_count (q : ℕ) (hq : 0 < q) :
    ∀ᶠ Y : ℕ in atTop, ∃ j ∈ Finset.Icc 1 1411,
      (countConstant / (4 * 395 * 1411)) * (Y : ℝ) /
          logScale Y ^ countExponent 395 ≤
        ((exactGapIndices ((2 * q) * j) Y).card : ℝ) := by
  classical
  let D := Finset.Icc 1 1411
  have hD : D.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hcard : D.card = 1411 := by simp [D, Nat.card_Icc]
  filter_upwards [Maynard.DoubleGapIndices.eventually_bounded_divisible_gap_count q hq] with Y hY
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image D
    (fun j => (exactGapIndices ((2 * q) * j) Y).card) hD
  have hsum : (∑ j ∈ D, (exactGapIndices ((2 * q) * j) Y).card) ≤
      1411 * (exactGapIndices ((2 * q) * j) Y).card := by
    calc
      _ ≤ ∑ _x ∈ D, (exactGapIndices ((2 * q) * j) Y).card :=
        Finset.sum_le_sum (fun x hx => hmax x hx)
      _ = _ := by simp [hcard]
  have hselected := (selected_card_le_sum_exact q Y hq).trans hsum
  have hreal : ((selectedGapIndices (2 * q) (2822 * q) Y).card : ℝ) ≤
      1411 * ((exactGapIndices ((2 * q) * j) Y).card : ℝ) := by exact_mod_cast hselected
  have hbound := hY.trans hreal
  refine ⟨j, hj, ?_⟩
  have heq : (countConstant / (4 * 395 * 1411)) * (Y : ℝ) /
      logScale Y ^ countExponent 395 =
        ((countConstant / (4 * 395)) * (Y : ℝ) /
          logScale Y ^ countExponent 395) / 1411 := by ring
  rw [heq]
  linarith

/-- A fixed multiple has the quantitative lower count on a cofinal set of
index scales. -/
theorem exists_multiple_frequent_count (q : ℕ) (hq : 0 < q) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 1411 ∧
      ∃ᶠ Y : ℕ in atTop,
        (countConstant / (4 * 395 * 1411)) * (Y : ℝ) /
            logScale Y ^ countExponent 395 ≤
          ((exactGapIndices ((2 * q) * j) Y).card : ℝ) := by
  have hf := (eventually_some_double_multiple_count q hq).frequently
  obtain ⟨j, hj, hfreq⟩ := (Filter.frequently_exists_finset (Finset.Icc 1 1411)).1 hf
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hfreq⟩

/-- For every positive `q`, one fixed positive gap `d ≤ 2822q`, divisible by
`2q`, has a universal logarithmic-power lower occurrence count on cofinal
scales and occurs on a strictly increasing sequence of indices. -/
theorem exists_quantitatively_recurring_double_multiple (q : ℕ) (hq : 0 < q) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2822 * q ∧ (2 * q) ∣ d ∧
      (∃ᶠ Y : ℕ in atTop,
        (countConstant / (4 * 395 * 1411)) * (Y : ℝ) /
            logScale Y ^ countExponent 395 ≤
          ((exactGapIndices d Y).card : ℝ)) ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d := by
  obtain ⟨j, hj0, hjmax, hcount⟩ := exists_multiple_frequent_count q hq
  let d := (2 * q) * j
  let c : ℝ := countConstant / (4 * 395 * 1411)
  have hc : 0 < c := by dsimp [c]; exact div_pos countConstant_pos (by norm_num)
  have hfreq : ∃ᶠ m : ℕ in atTop, primeGap m = d :=
    frequently_gap_of_frequent_count hc (countExponent 395) hcount
  obtain ⟨n, hn, hngap⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hsize : d ≤ 2822 * q := by
    dsimp [d]
    calc
      _ ≤ (2 * q) * 1411 := Nat.mul_le_mul_left (2 * q) hjmax
      _ = _ := by ring
  have hdouble : 0 < 2 * q := by omega
  exact ⟨d, Nat.mul_pos hdouble hj0, hsize, dvd_mul_right (2 * q) j,
    hcount, n, hn, hngap⟩

#print axioms selected_card_le_sum_exact
#print axioms eventually_some_double_multiple_count
#print axioms exists_multiple_frequent_count
#print axioms exists_quantitatively_recurring_double_multiple

end Maynard.DoubleRecurrence
