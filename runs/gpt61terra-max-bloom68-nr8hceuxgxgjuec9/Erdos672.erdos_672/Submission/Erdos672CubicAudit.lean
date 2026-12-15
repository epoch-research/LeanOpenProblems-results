import Submission.Erdos672CubicApplications
import Submission.Erdos672CubicMixedAnchor

/-!
# Reproducible axiom audit for the cubic results

Run `lake env lean Submission/Erdos672CubicAudit.lean`.  The declarations
below should depend only on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound` (or a subset thereof).
-/

example (a b c : ℚ) :
    a^3+c^3=2*b^3 ↔ (a=b ∧ b=c) ∨ (b=0 ∧ a= -c) :=
  Erdos672CubicDescent.rational_cubes_in_arithmetic_progression_iff a b c

example (l : ℕ) (hl : 3 ∣ l) : Erdos672.Erdos672With 3 l :=
  Erdos672CubicApplications.erdos672_three_multiple_three l hl

example : Erdos672.Erdos672With 3 3 := Erdos672CubicApplications.erdos672_three_three

#print axioms Erdos672CubicDescent.residue8
#print axioms Erdos672CubicDescent.partner_quartic_no_primitive
#print axioms Erdos672CubicDescent.first_square_has_square_half
#print axioms Erdos672CubicDescent.first_curve_no_square_point
#print axioms Erdos672CubicDescent.first_curve_rational_point
#print axioms Erdos672CubicDescent.mordell_minus_twentyseven_rational_point
#print axioms Erdos672CubicDescent.rational_cubes_in_arithmetic_progression
#print axioms Erdos672CubicDescent.rational_cubes_in_arithmetic_progression_iff
#print axioms Erdos672CubicDescent.cubic_plus_one_nonpositive_point
#print axioms Erdos672CubicDescent.positive_rational_AP_product_not_cube
#print axioms Erdos672CubicDescent.positive_rational_AP_product_not_multiple_three
#print axioms Erdos672CubicApplications.powers_multiple_three_AP
#print axioms Erdos672CubicApplications.no_common_powerclass_in_positive_AP
#print axioms Erdos672CubicApplications.no_positive_two_four_cube_pattern
#print axioms Erdos672CubicApplications.three_coprime_AP_terms_not_cube
#print axioms Erdos672CubicApplications.positive_three_term_nat_product_not_multiple_three
#print axioms ExploreAP.erdos_formula_iff
#print axioms Erdos672CubicApplications.erdos672_three_multiple_three
#print axioms Erdos672CubicApplications.erdos672_three_three
#print axioms Erdos672CubicApplications.erdos672_three_nine
#print axioms Erdos672CubicApplications.sparse_six_product_not_multiple_three
#print axioms Erdos672CubicApplications.sparse_six_product_not_multiple_three_second
#print axioms Erdos672CubicCommonAnchor.selected_product_cube_of_common_anchor
#print axioms Erdos672CubicCommonAnchor.no_common_anchor_mod_three
#print axioms Erdos672CubicCommonAnchor.no_universal_anchor_multiple_three
#print axioms Erdos672PrimeRows.prime_valuation_rows_of_power
#print axioms Erdos672CubicMixedAnchor.perfect_power_requires_another_anchor
#print axioms Erdos672CubicMixedAnchor.perfect_power_requires_two_nonzero_small_rows
