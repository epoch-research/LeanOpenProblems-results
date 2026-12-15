import Submission.Erdos672PairGrouping

/-!
# Reciprocal-index boundary obstructions

The square theorem uses the proved rational four-squares theorem.  The odd
reduction takes the no-three-positive-powers statement as an explicit
hypothesis; Darmon--Merel is not introduced as a Lean axiom.  Nothing here
uses either placeholder in `Spec.lean`.
-/

namespace Erdos672Reciprocal

set_option maxHeartbeats 2000000

/-- The four index equations already force the base to vanish, even if the
common difference has either sign or is zero. -/
theorem four_reciprocals_force_zero (n d a b c e : ℚ)
    (h12 : n+12*d=12*a^2) (h6 : n+6*d=6*b^2)
    (h4 : n+4*d=4*c^2) (h3 : n+3*d=3*e^2) : n=0 := by
  have hAP1 : a^2+c^2=2*b^2 := by nlinarith [h12,h6,h4]
  have hAP2 : b^2+e^2=2*c^2 := by nlinarith [h6,h4,h3]
  have heq := ConcordantDescent.fermat_four_squares_rat a b c e hAP1 hAP2
  nlinarith [h12,h6,heq]

/-- A complete square-boundary pattern needs only offsets `3,4,6,12`. -/
theorem endpoint_square_pattern_forces_zero (n d : ℚ) (f : ℕ → ℚ)
    (hrepr : ∀ i ∈ ({3,4,6,12} : Finset ℕ),
      n+(i : ℚ)*d=(i : ℚ)*(f i)^2) : n=0 := by
  have h3 : n+3*d=3*(f 3)^2 := by simpa using hrepr 3 (by norm_num)
  have h4 : n+4*d=4*(f 4)^2 := by simpa using hrepr 4 (by norm_num)
  have h6 : n+6*d=6*(f 6)^2 := by simpa using hrepr 6 (by norm_num)
  have h12 : n+12*d=12*(f 12)^2 := by simpa using hrepr 12 (by norm_num)
  exact four_reciprocals_force_zero n d (f 12) (f 6) (f 4) (f 3) h12 h6 h4 h3

/-- Squarefree coefficients are absorbed into the roots. -/
theorem endpoint_squarefree_pattern_forces_zero (n d : ℚ) (A B X : ℕ → ℚ)
    (hB : ∀ i ∈ ({3,4,6,12} : Finset ℕ), B i ≠ 0)
    (hindex : ∀ i ∈ ({3,4,6,12} : Finset ℕ), (i : ℚ)=A i*(B i)^2)
    (hterm : ∀ i ∈ ({3,4,6,12} : Finset ℕ), n+(i : ℚ)*d=A i*(X i)^2) : n=0 := by
  apply endpoint_square_pattern_forces_zero n d (fun i => X i/B i)
  intro i hi
  exact Erdos672PairGrouping.absorb_index_power (hB i hi) (hindex i hi) (hterm i hi)

/-- The three-index odd-power reduction.  Its global number-theoretic input
is an explicit argument, not a new axiom. -/
theorem no_positive_three_reciprocal_pattern (n d : ℚ)
    (hn : 0<n) (hpos6 : 0<n+6*d) (l : ℕ)
    (hno : Erdos672PairGrouping.NoPositiveThreePowerAP l)
    (a b c : ℚ) (h6 : n+6*d=6*a^l)
    (h3 : n+3*d=3*b^l) (h2 : n+2*d=2*c^l) : False := by
  have ha : 0<a^l := by nlinarith [h6]
  have hab : a^l<b^l := by nlinarith [h6,h3]
  have hAP : a^l+c^l=2*b^l := by nlinarith [h6,h3,h2]
  exact hno a b c ha hab hAP

/-- Exact signed nonboundary point on the mixed cubic twist. -/
theorem signed_cubic_point :
    (9 : ℚ) = 9*(1 : ℚ)^3 ∧
    9+(-5 : ℚ) = 4*(1 : ℚ)^3 ∧
    9+2*(-5 : ℚ) = (-1 : ℚ)^3 ∧
    9+3*(-5 : ℚ) = 6*(-1 : ℚ)^3 := by
  norm_num

#print axioms four_reciprocals_force_zero
#print axioms endpoint_square_pattern_forces_zero
#print axioms endpoint_squarefree_pattern_forces_zero
#print axioms no_positive_three_reciprocal_pattern
#print axioms signed_cubic_point

end Erdos672Reciprocal
