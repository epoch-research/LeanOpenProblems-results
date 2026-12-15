import Submission.Erdos68Denominator

/-!
# A larger finite denominator exclusion

This file strengthens the finite exclusion without assuming irrationality.
The cutoff is the first 100 terms, through `1 / (101! - 1)`; the tail starts
at `1 / (102! - 1)`.

For efficient exact arithmetic, each summand is rounded down to a multiple
of `10⁻¹⁷⁰`.  The rounding error for the 100 terms is at most `100 / 10^170`.
The two resulting integer comparisons are checked by kernel reduction, and
the geometric tail estimate comes from `Erdos68Denominator`.
-/

namespace Erdos68Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

private def largeScale : ℕ := 10 ^ 170

private def roundedTerm (n : ℕ) : ℕ :=
  largeScale / ((n + 2).factorial - 1)

private def roundedPartial (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, roundedTerm n

/-- Each rounded term lies on a grid of mesh `1 / largeScale` and is rounded down. -/
private lemma roundedTerm_bounds (n : ℕ) :
    (roundedTerm n : ℝ) / (largeScale : ℝ) ≤ term n ∧
    term n ≤ ((roundedTerm n + 1 : ℕ) : ℝ) / (largeScale : ℝ) := by
  have hscaleNat : 0 < largeScale := by
    dsimp [largeScale]
    positivity
  have hscale : (0 : ℝ) < largeScale := by exact_mod_cast hscaleNat
  have hfact : 2 ≤ (n + 2).factorial := by
    simpa using (Nat.factorial_le (show 2 ≤ n + 2 by omega))
  let m : ℕ := (n + 2).factorial - 1
  have hm : 0 < m := by dsimp [m]; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : term n = 1 / (m : ℝ) := by
    dsimp [term, m]
    rw [Nat.cast_sub (by omega : 1 ≤ (n + 2).factorial)]
    norm_num
  have hle : roundedTerm n * m ≤ largeScale := by
    dsimp [roundedTerm, m]
    exact Nat.div_mul_le_self largeScale _
  have hlt : largeScale < (roundedTerm n + 1) * m := by
    apply (Nat.div_lt_iff_lt_mul hm).1
    dsimp [roundedTerm, m]
    exact Nat.lt_succ_self _
  have hleR : (roundedTerm n : ℝ) * (m : ℝ) ≤ (largeScale : ℝ) := by
    exact_mod_cast hle
  have hltR : (largeScale : ℝ) < ((roundedTerm n + 1 : ℕ) : ℝ) * (m : ℝ) := by
    exact_mod_cast hlt
  rw [ht]
  constructor
  · apply (div_le_div_iff₀ hscale hmR).2
    simpa using hleR
  · apply (div_le_div_iff₀ hmR hscale).2
    simpa using hltR.le

/-- The sum of the rounding errors is bounded by `N / largeScale`. -/
private lemma roundedPartial_bounds (N : ℕ) :
    (roundedPartial N : ℝ) / (largeScale : ℝ) ≤ partialSum N ∧
    partialSum N ≤ ((roundedPartial N + N : ℕ) : ℝ) / (largeScale : ℝ) := by
  have hLower := Finset.sum_le_sum (s := Finset.range N)
    (fun n _ => (roundedTerm_bounds n).1)
  have hUpper := Finset.sum_le_sum (s := Finset.range N)
    (fun n _ => (roundedTerm_bounds n).2)
  constructor
  · simpa only [roundedPartial, Nat.cast_sum, Finset.sum_div, partialSum] using hLower
  · simpa [partialSum, roundedPartial, ← Finset.sum_div, ← Nat.cast_sum,
      Finset.sum_add_distrib, Finset.card_range] using hUpper

/--
The exact integer comparisons underlying the cutoff-100 bracket.  The last
summand on the left of the second comparison is a tail budget in grid units.
`decide +kernel` proves both comparisons by kernel reduction.
-/
private theorem rounded_integer_certificate :
    987136663650357642007233247070932448489305531806266911357176909104315348949965713 *
        largeScale <
      roundedPartial 100 *
        787505100552844755668237996231215748542801744267270602833970259548465645948279047 ∧
    (roundedPartial 100 + 100 + 105029635) *
        103747638354925880075978087146332438218709749663277652692451583098081146391604672 <
      130047535584708358433848115269656573600216032868699695953240492649531422181940471 *
        largeScale := by
  decide +kernel

/-- The finite partial sum and geometric tail lie strictly between the given endpoints. -/
theorem index100_certificate :
    (987136663650357642007233247070932448489305531806266911357176909104315348949965713 : ℝ) /
        787505100552844755668237996231215748542801744267270602833970259548465645948279047 <
      partialSum 100 ∧
    partialSum 100 + ((103 : ℝ) / 102) * term 100 <
      (130047535584708358433848115269656573600216032868699695953240492649531422181940471 : ℝ) /
        103747638354925880075978087146332438218709749663277652692451583098081146391604672 := by
  have hscale : (0 : ℝ) < largeScale := by
    dsimp [largeScale]
    positivity
  have hl :
      (987136663650357642007233247070932448489305531806266911357176909104315348949965713 : ℝ) /
          787505100552844755668237996231215748542801744267270602833970259548465645948279047 <
        (roundedPartial 100 : ℝ) / (largeScale : ℝ) := by
    apply (div_lt_div_iff₀ (by norm_num) hscale).2
    exact_mod_cast rounded_integer_certificate.1
  have hu :
      ((roundedPartial 100 + 100 + 105029635 : ℕ) : ℝ) / (largeScale : ℝ) <
        (130047535584708358433848115269656573600216032868699695953240492649531422181940471 : ℝ) /
          103747638354925880075978087146332438218709749663277652692451583098081146391604672 := by
    apply (div_lt_div_iff₀ hscale (by norm_num)).2
    exact_mod_cast rounded_integer_certificate.2
  have htail : ((103 : ℝ) / 102) * term 100 <
      (105029635 : ℝ) / (largeScale : ℝ) := by
    norm_num [term, Nat.factorial, largeScale]
  have hb := roundedPartial_bounds 100
  constructor
  · exact hl.trans_le hb.1
  · calc
      partialSum 100 + ((103 : ℝ) / 102) * term 100
          ≤ ((roundedPartial 100 + 100 : ℕ) : ℝ) / (largeScale : ℝ) +
              ((103 : ℝ) / 102) * term 100 := add_le_add_left hb.2 _
      _ < ((roundedPartial 100 + 100 : ℕ) : ℝ) / (largeScale : ℝ) +
            (105029635 : ℝ) / (largeScale : ℝ) := add_lt_add_right htail _
      _ = ((roundedPartial 100 + 100 + 105029635 : ℕ) : ℝ) /
            (largeScale : ℝ) := by
        push_cast
        ring
      _ < _ := hu

/-- A strict Farey bracket for the factorial-minus-one series at cutoff 100. -/
theorem farey_bracket_100 :
    (987136663650357642007233247070932448489305531806266911357176909104315348949965713 : ℝ) /
        787505100552844755668237996231215748542801744267270602833970259548465645948279047 <
      (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) ∧
    (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) <
      (130047535584708358433848115269656573600216032868699695953240492649531422181940471 : ℝ) /
        103747638354925880075978087146332438218709749663277652692451583098081146391604672 := by
  change
    (987136663650357642007233247070932448489305531806266911357176909104315348949965713 : ℝ) /
        787505100552844755668237996231215748542801744267270602833970259548465645948279047 <
      series ∧
    series <
      (130047535584708358433848115269656573600216032868699695953240492649531422181940471 : ℝ) /
        103747638354925880075978087146332438218709749663277652692451583098081146391604672
  constructor
  · exact index100_certificate.1.trans (partial_lt_series 100)
  · have hu : series ≤ partialSum 100 + ((103 : ℝ) / 102) * term 100 := by
      convert series_le_partial_add_tail 100 using 1
      norm_num
    exact hu.trans_lt index100_certificate.2

/-- The two large endpoints have determinant one. -/
theorem farey_determinant_100 :
    (130047535584708358433848115269656573600216032868699695953240492649531422181940471 : ℤ) *
        787505100552844755668237996231215748542801744267270602833970259548465645948279047 -
      987136663650357642007233247070932448489305531806266911357176909104315348949965713 *
        103747638354925880075978087146332438218709749663277652692451583098081146391604672 = 1 := by
  norm_num

/-- Any rational value of the series has denominator at least the sum of the two Farey denominators. -/
theorem rational_denominator_bound_100 (q : ℚ)
    (hq : (q : ℝ) = ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) :
    891252738907770635744216083377548186761511493930548255526421842646546792339883719 ≤
      q.den := by
  have hl := farey_bracket_100.1
  have hu := farey_bracket_100.2
  rw [← hq] at hl hu
  have h := farey_denominator_bound
    987136663650357642007233247070932448489305531806266911357176909104315348949965713
    787505100552844755668237996231215748542801744267270602833970259548465645948279047
    130047535584708358433848115269656573600216032868699695953240492649531422181940471
    103747638354925880075978087146332438218709749663277652692451583098081146391604672
    (by norm_num) (by norm_num) farey_determinant_100 q hl hu
  norm_num at h
  exact_mod_cast h

/-- In particular, every rational value of the series has denominator greater than `10^80`. -/
theorem rational_denominator_gt_pow80 (q : ℚ)
    (hq : (q : ℝ) = ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) :
    10 ^ 80 < q.den := by
  have hpow : (10 : ℕ) ^ 80 <
      891252738907770635744216083377548186761511493930548255526421842646546792339883719 := by
    norm_num
  exact hpow.trans_le (rational_denominator_bound_100 q hq)

#print axioms farey_bracket_100
#print axioms rational_denominator_bound_100
#print axioms rational_denominator_gt_pow80

end Erdos68Finite
