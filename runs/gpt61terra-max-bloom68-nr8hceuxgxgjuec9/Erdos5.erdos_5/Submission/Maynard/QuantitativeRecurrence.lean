import Submission.Maynard.QuantitativeGapIndices
import Submission.Maynard.ExplicitGap

/-!
# A quantitatively recurring even gap in each modulus

The quantitative count of bounded gaps divisible by `q` can be split among
at most 3,176 possible multiples `q, 2q, ..., 3176q`.  A finite pigeonhole
argument fixes one of them on a cofinal sequence of index bounds.  Its
occurrence count is at least a positive universal constant times
`Y / (1+log Y)^K` along that sequence.  The selected gap is positive, even,
and occurs infinitely often.  No claim is made that the same lower bound holds
at every sufficiently large `Y`, or that every multiple occurs.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

set_option maxRecDepth 32768

namespace Maynard.QuantitativeRecurrence

open Maynard.QuantitativeGapIndices Maynard.QuantitativeCount
open Maynard.ShiftedQuantitative Maynard.ExplicitGap GPY.ScaleBounds

/-- Indices up to `Y` at which the consecutive prime gap equals `d`. -/
noncomputable def exactGapIndices (d Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 Y).filter (fun m => primeGap m = d)

/-- A fixed logarithmic power grows more slowly than the index scale. -/
theorem tendsto_index_div_logScale_pow (E : ℕ) :
    Tendsto (fun Y : ℕ => (Y : ℝ) / logScale Y ^ E) atTop atTop := by
  have hsmall := tendsto_logScale_pow_div_sqrt E
  have hroot : Tendsto (fun Y : ℕ => Real.sqrt (Y : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hmaj : ∀ᶠ Y : ℕ in atTop,
      Real.sqrt (Y : ℝ) ≤ (Y : ℝ) / logScale Y ^ E := by
    filter_upwards [hsmall.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_ge_atTop 1] with Y hs hY
    have hY' : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
    have hr : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.2 hY'
    have hL : 0 < logScale Y := by have := logScale_ge_one Y; linarith
    have hpow : 0 < logScale Y ^ E := pow_pos hL _
    have hs' : logScale Y ^ E ≤ Real.sqrt (Y : ℝ) := by
      have hh := (div_lt_iff₀ hr).mp hs
      linarith
    apply (le_div_iff₀ hpow).2
    calc
      Real.sqrt (Y : ℝ) * logScale Y ^ E ≤
          Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) :=
        mul_le_mul_of_nonneg_left hs' hr.le
      _ = (Y : ℝ) := by rw [← pow_two, Real.sq_sqrt hY'.le]
  exact tendsto_atTop_mono' atTop hmaj hroot

/-- Every selected gap is one of `q*j`, `1 ≤ j ≤ 3176`, so the selected
index count is bounded by the sum of the corresponding exact counts. -/
theorem selected_card_le_sum_exact (q Y : ℕ) (hq : 0 < q) :
    (selectedGapIndices q (3176 * q) Y).card ≤
      ∑ j ∈ Finset.Icc 1 3176, (exactGapIndices (q * j) Y).card := by
  classical
  let D := Finset.Icc 1 3176
  let U := D.biUnion (fun j => exactGapIndices (q * j) Y)
  have hsub : selectedGapIndices q (3176 * q) Y ⊆ U := by
    intro m hm
    have hm' : m ∈ Finset.Icc 0 Y ∧ q ∣ primeGap m ∧ primeGap m ≤ 3176 * q := by
      simpa only [selectedGapIndices, Finset.mem_filter] using hm
    obtain ⟨j, hj⟩ := hm'.2.1
    have hgap : primeGap m = q * j := hj
    have hjpos : 0 < j := by
      have hh := primeGap_pos m
      rw [hgap] at hh
      exact Nat.pos_of_mul_pos_left hh
    have hjle : j ≤ 3176 := by
      have hh := hm'.2.2
      rw [hgap, Nat.mul_comm 3176 q] at hh
      exact Nat.le_of_mul_le_mul_left hh hq
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_Icc.mpr ⟨hjpos, hjle⟩, ?_⟩
    simpa only [exactGapIndices, Finset.mem_filter] using ⟨hm'.1, hgap⟩
  calc
    _ ≤ U.card := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le

/-- At every sufficiently large index scale, one of the 3,176 candidate
multiples carries at least a `1/3176` share of the quantitative count. -/
theorem eventually_some_multiple_count (q : ℕ) (hq : 0 < q) :
    ∀ᶠ Y : ℕ in atTop, ∃ j ∈ Finset.Icc 1 3176,
      (countConstant / (4 * 422 * 3176)) * (Y : ℝ) /
          logScale Y ^ countExponent 422 ≤
        ((exactGapIndices (q * j) Y).card : ℝ) := by
  classical
  let D := Finset.Icc 1 3176
  have hD : D.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hcard : D.card = 3176 := by simp [D, Nat.card_Icc]
  filter_upwards [eventually_bounded_divisible_gap_count q hq] with Y hY
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image D
    (fun j => (exactGapIndices (q * j) Y).card) hD
  have hsum : (∑ j ∈ D, (exactGapIndices (q * j) Y).card) ≤
      3176 * (exactGapIndices (q * j) Y).card := by
    calc
      _ ≤ ∑ _x ∈ D, (exactGapIndices (q * j) Y).card :=
        Finset.sum_le_sum (fun x hx => hmax x hx)
      _ = _ := by simp [hcard]
  have hselected := (selected_card_le_sum_exact q Y hq).trans hsum
  have hreal : ((selectedGapIndices q (3176 * q) Y).card : ℝ) ≤
      3176 * ((exactGapIndices (q * j) Y).card : ℝ) := by exact_mod_cast hselected
  have hbound := hY.trans hreal
  refine ⟨j, hj, ?_⟩
  have heq : (countConstant / (4 * 422 * 3176)) * (Y : ℝ) /
      logScale Y ^ countExponent 422 =
        ((countConstant / (4 * 422)) * (Y : ℝ) /
          logScale Y ^ countExponent 422) / 3176 := by ring
  rw [heq]
  linarith

/-- A fixed multiple has the quantitative lower count on a cofinal set of
index scales. -/
theorem exists_multiple_frequent_count (q : ℕ) (hq : 0 < q) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3176 ∧
      ∃ᶠ Y : ℕ in atTop,
        (countConstant / (4 * 422 * 3176)) * (Y : ℝ) /
            logScale Y ^ countExponent 422 ≤
          ((exactGapIndices (q * j) Y).card : ℝ) := by
  have hf := (eventually_some_multiple_count q hq).frequently
  obtain ⟨j, hj, hfreq⟩ := (Filter.frequently_exists_finset (Finset.Icc 1 3176)).1 hf
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hfreq⟩

/-- A cofinal quantitative count for one gap forces that gap to occur
at arbitrarily large indices. -/
theorem frequently_gap_of_frequent_count {d : ℕ} {c : ℝ} (hc : 0 < c) (E : ℕ)
    (hfreq : ∃ᶠ Y : ℕ in atTop,
      c * (Y : ℝ) / logScale Y ^ E ≤ ((exactGapIndices d Y).card : ℝ)) :
    ∃ᶠ m : ℕ in atTop, primeGap m = d := by
  have hgrowth : Tendsto (fun Y : ℕ => c * ((Y : ℝ) / logScale Y ^ E)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc (tendsto_index_div_logScale_pow E)
  rw [Filter.frequently_atTop]
  intro N
  have hfreq' := hfreq.and_eventually (hgrowth.eventually_gt_atTop (N : ℝ))
  obtain ⟨Y, hcount, hlarge⟩ := hfreq'.exists
  have hgt : (N : ℝ) < ((exactGapIndices d Y).card : ℝ) := by
    have heq : c * ((Y : ℝ) / logScale Y ^ E) =
        c * (Y : ℝ) / logScale Y ^ E := by ring
    rw [heq] at hlarge
    exact hlarge.trans_le hcount
  by_contra hnone
  push Not at hnone
  have hsub : exactGapIndices d Y ⊆ Finset.range N := by
    intro m hm
    have hm' : m ∈ Finset.Icc 0 Y ∧ primeGap m = d := by
      simpa only [exactGapIndices, Finset.mem_filter] using hm
    apply Finset.mem_range.mpr
    by_contra hnot
    have hge : N ≤ m := by omega
    exact hnone m hge hm'.2
  have hcard : (exactGapIndices d Y).card ≤ N := by
    simpa using Finset.card_le_card hsub
  have hcardR : ((exactGapIndices d Y).card : ℝ) ≤ N := by exact_mod_cast hcard
  linarith

/-- For every positive `q`, some positive even gap `d ≤ 3176q`, divisible
by `q`, has at least `c Y/(1+log Y)^K` occurrences for cofinally many `Y`.
The constant `c` and exponent `K` are independent of `q`. -/
theorem exists_quantitatively_recurring_even_gap (q : ℕ) (hq : 0 < q) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 3176 * q ∧ q ∣ d ∧ Even d ∧
      (∃ᶠ Y : ℕ in atTop,
        (countConstant / (4 * 422 * 3176)) * (Y : ℝ) /
            logScale Y ^ countExponent 422 ≤
          ((exactGapIndices d Y).card : ℝ)) ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, primeGap (n i) = d := by
  obtain ⟨j, hj0, hjmax, hcount⟩ := exists_multiple_frequent_count q hq
  let d := q * j
  let c : ℝ := countConstant / (4 * 422 * 3176)
  have hc : 0 < c := by dsimp [c]; exact div_pos countConstant_pos (by norm_num)
  have hfreq : ∃ᶠ m : ℕ in atTop, primeGap m = d :=
    frequently_gap_of_frequent_count hc (countExponent 422) hcount
  obtain ⟨m, hm, heq⟩ := (Filter.frequently_atTop.mp hfreq) 1
  have heven : Even d := by rw [← heq]; exact primeGap_even hm
  obtain ⟨n, hn, hngap⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hsize : d ≤ 3176 * q := by
    dsimp [d]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left q hjmax
  exact ⟨d, Nat.mul_pos hq hj0, hsize, dvd_mul_right q j, heven, hcount, n, hn, hngap⟩

#print axioms tendsto_index_div_logScale_pow
#print axioms selected_card_le_sum_exact
#print axioms eventually_some_multiple_count
#print axioms exists_multiple_frequent_count
#print axioms frequently_gap_of_frequent_count
#print axioms exists_quantitatively_recurring_even_gap

end Maynard.QuantitativeRecurrence
