import Submission.Erdos672CubicThreeTwist
import Submission.Erdos672FourCubicRefinedReduction

/-!
# Eliminating the common-anchor profiles at length four

The Eisenstein descent proves unconditionally that the common-anchor cubic
has no rational points with nonzero third coordinate.  Every putative
primitive four-term power of exponent divisible by three therefore lies in
one of the two mixed profiles.  The last results give precise positive
rational necessary conditions; they are not the full length-four theorem.
-/

namespace Erdos672FourCubicGlobalReduction

open Erdos672CubicThreeTwist Erdos672FourCubicPartial Erdos672FourCubicRows
  Erdos672FourCubicReduction Erdos672FourCubicRefinedReduction

/-- The common-anchor cubic has no nontrivial rational point. -/
theorem no_common_curve_point : ¬ CommonCurvePoint := by
  rintro ⟨x,y,z,hz,h⟩
  exact rational_three_not_sum_cubes x y z hz h

/-- Neither common-anchor profile can occur, independently of `d` and gcd. -/
theorem common_profile_impossible {n d : ℕ} (hn : 0 < n) :
    ¬ CubeProfile n d 36 1 2 3 := by
  intro h
  exact no_common_curve_point (common_profile_gives_curve_point hn h)

theorem reversed_common_profile_impossible {n d : ℕ} (hn : 0 < n) :
    ¬ CubeProfile n d 3 2 1 36 := by
  intro h
  exact no_common_curve_point (reversed_common_profile_gives_curve_point hn h)

/-- Only the mixed cubic profiles can remain for a length-four perfect
power whose exponent is divisible by three. -/
theorem mixed_profiles_of_product4_multiple_three {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hp : product4 n d = q^l) :
    CubeProfile n d 9 4 1 6 ∨ CubeProfile n d 6 1 4 9 := by
  rcases four_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h | h | h
  · exact False.elim (common_profile_impossible hn h)
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (reversed_common_profile_impossible hn h)

/-- The only surviving quotient obstruction is the positive mixed condition,
with the four-prime congruence carried by a numerator/denominator pair. -/
theorem product4_power_gives_positive_mixed_point {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hp : product4 n d = q^l) : PositiveMixedCubicRatioPoint := by
  rcases product4_power_gives_refined_point hn hd hcop hl hp with h | h
  · exact False.elim (no_common_curve_point h)
  · exact h

/-- If the exact length-four specification fails for an exponent divisible
by three, the positive mixed cubic-ratio condition must hold. -/
theorem failure_of_erdos672_four_gives_positive_mixed_point
    (l : ℕ) (hl : 3 ∣ l) (hfailure : ¬ Erdos672.Erdos672With 4 l) :
    PositiveMixedCubicRatioPoint := by
  rcases failure_of_erdos672_four_gives_refined_point l hl hfailure with h | h
  · exact False.elim (no_common_curve_point h)
  · exact h

/-- The bounded genus-two oval is also an unconditional necessary condition. -/
theorem failure_of_erdos672_four_gives_positive_genus_two_point
    (l : ℕ) (hl : 3 ∣ l) (hfailure : ¬ Erdos672.Erdos672With 4 l) :
    PositiveMixedQuotientPoint := by
  rcases failure_of_erdos672_four_gives_curve_point l hl hfailure with h | h
  · exact False.elim (no_common_curve_point h)
  · exact h

#print axioms no_common_curve_point
#print axioms common_profile_impossible
#print axioms reversed_common_profile_impossible
#print axioms mixed_profiles_of_product4_multiple_three
#print axioms product4_power_gives_positive_mixed_point
#print axioms failure_of_erdos672_four_gives_positive_mixed_point
#print axioms failure_of_erdos672_four_gives_positive_genus_two_point

end Erdos672FourCubicGlobalReduction
