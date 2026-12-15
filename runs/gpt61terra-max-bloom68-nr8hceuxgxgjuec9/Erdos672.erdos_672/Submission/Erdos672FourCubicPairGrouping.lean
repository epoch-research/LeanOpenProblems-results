import Submission.Erdos672CubicDescent
/-!
# Pair grouping and the step cubeclass

A four-term AP produces a three-term AP whose product is the original
product times the square of the step.  For a nonzero cube original product,
the new product is a cube exactly when the step is a rational cube.  The
new AP is nonconstant over the rationals (the exceptional ratio would have
square root 17).  Thus the checked positive three-term theorem gives a short,
gcd-free proof of the positive cube-step case.  This does not cover general
steps; for example 5 is a 2- and 3-unit but not a rational cube.
-/
namespace Erdos672FourCubicPairGrouping
open Erdos672CubicDescent

/-- Pair grouping turns a four-term AP into another three-term AP. -/
theorem pair_grouping_AP (n d : ℚ) :
    n*(n+3*d)+2*d^2=2*((n+d)*(n+2*d)/2) := by ring

/-- Its product differs from the original four-term product by `d²`. -/
theorem pair_grouping_product (n d : ℚ) :
    (n*(n+3*d))*((n+d)*(n+2*d)/2)*(2*d^2) =
      (n*(n+d)*(n+2*d)*(n+3*d))*d^2 := by ring

/-- Over the rationals, if a square is a cube, the base is a cube. -/
theorem rational_square_cube_iff_cube (d : ℚ) :
    (∃ s : ℚ, d^2=s^3) ↔ ∃ t : ℚ, d=t^3 := by
  constructor
  · intro h
    by_cases hd : d=0
    · exact ⟨0,by simp [hd]⟩
    · obtain ⟨s,hs⟩ := h
      refine ⟨s^2/d,?_⟩
      field_simp
      nlinarith [hs]
  · rintro ⟨t,rfl⟩
    refine ⟨t^2,?_⟩
    ring

/-- Assuming the original product is a nonzero cube, the grouped AP product
is a cube exactly when the step is a rational cube. -/
theorem grouped_AP_product_cube_iff_step_cube (n d q : ℚ) (hq : q ≠ 0)
    (hp : n*(n+d)*(n+2*d)*(n+3*d)=q^3) :
    (∃ r : ℚ, (n*(n+3*d))*((n+d)*(n+2*d)/2)*(2*d^2)=r^3) ↔
      ∃ t : ℚ, d=t^3 := by
  rw [pair_grouping_product,hp]
  constructor
  · rintro ⟨r,hr⟩
    apply (rational_square_cube_iff_cube d).mp
    refine ⟨r/q,?_⟩
    field_simp
    nlinarith [hr]
  · intro h
    obtain ⟨s,hs⟩ := (rational_square_cube_iff_cube d).mpr h
    exact ⟨q*s,by rw [mul_pow,←hs]⟩

/-- Example of an allowed 2- and 3-unit step that is not a rational cube. -/
theorem five_is_unit_at_two_and_three_and_not_cube :
    ¬ 2 ∣ (5:ℕ) ∧ ¬ 3 ∣ (5:ℕ) ∧ ∀ t : ℚ, (5:ℚ) ≠ t^3 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro t h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv := congrArg (padicValRat 5) h
  have hp : padicValRat 5 (5:ℚ)=1 := by simpa using (padicValRat.self (p:=5) (by decide))
  rw [hp,padicValRat.pow] at hv
  norm_num at hv
  omega


/-- The grouped AP is nonconstant over the rationals for nonzero step.
Its only possible constant ratio would give a rational square root of 17. -/
theorem grouped_AP_nonconstant (n d : ℚ) (hd : d ≠ 0) :
    n*(n+3*d) ≠ (n+d)*(n+2*d)/2 := by
  intro h
  have hs : ((2*n+3*d)/d)^2=17 := by
    field_simp
    nlinarith [h]
  have hsq : IsSquare (17:ℚ) := (isSquare_iff_exists_sq _).mpr ⟨(2*n+3*d)/d, hs.symm⟩
  have hnat : IsSquare (17:ℕ) := Rat.isSquare_natCast_iff.mp (by simpa using hsq)
  exact (by norm_num : Nat.Prime 17).not_isSquare hnat

/-- Elementary positivity-sensitive cube-step obstruction, using only the
already-proved three-term cube-product theorem. -/
theorem positive_four_cube_product_impossible_for_cube_step
    (n d q t : ℚ) (hn : 0<n) (hd : 0<d) (hstep : d=t^3) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^3 := by
  intro hp
  have hA : 0 < n*(n+3*d) := mul_pos hn (by linarith)
  have hB : 0 < (n+d)*(n+2*d)/2 := div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hC : 0 < 2*d^2 := by positivity
  have hAP := pair_grouping_AP n d
  have hne := grouped_AP_nonconstant n d (ne_of_gt hd)
  have hprod : (n*(n+3*d))*((n+d)*(n+2*d)/2)*(2*d^2)=(q*t^2)^3 := by
    rw [pair_grouping_product,hp,hstep]
    ring
  exact (positive_rational_AP_product_not_cube _ _ _ _ hA hB hC hAP hne) hprod

#print axioms grouped_AP_product_cube_iff_step_cube
#print axioms five_is_unit_at_two_and_three_and_not_cube
#print axioms grouped_AP_nonconstant
#print axioms positive_four_cube_product_impossible_for_cube_step

end Erdos672FourCubicPairGrouping
