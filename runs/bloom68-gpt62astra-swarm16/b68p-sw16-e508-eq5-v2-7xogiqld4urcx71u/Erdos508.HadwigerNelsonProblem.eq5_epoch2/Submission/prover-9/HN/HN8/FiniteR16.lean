import Submission.HN.HN8.Finite
import Submission.HN.R16CloseCircles

/-!
# Applying the close-circles theorem

`HN8.Finite` needs no import of the close-circles proof. This optional adapter
instantiates its hypotheses with the actual theorems from `R16CloseCircles`.
-/

namespace HN8

open scoped ComplexConjugate

/-- The complex input, directly from the finite obstruction theorem. -/
theorem r16CloseCircleObstruction : CloseCircleObstruction :=
  @R16Circles.finite_obstruction_complex

/-- The original Euclidean-plane graph input, for the alternative route via
`closeCircleObstruction_of_plane`. -/
theorem r16PlaneCloseCircleObstruction : PlaneCloseCircleObstruction :=
  @R16Circles.exists_finite_nonbipartite_two_circles

/-- The finite transverse witness at `1, exp(it)`, with no geometric hypothesis
other than the two bounds on `t`. -/
theorem exists_transverse_finset_r16 {t : ℝ} (ht : 0 < t) (ht16 : t < 1 / 16) :
    ∃ W : Finset ℂ,
      (∀ w : W, ∃ c ∈ ({1, (Circle.exp t : ℂ)} : Set ℂ),
        ‖(w : ℂ) - c‖ = 1 ∧ ((w : ℂ) * conj c).im ≠ 0) ∧
      ∀ f : W → Fin 2, ¬ FinUnitProper W f :=
  exists_transverse_finset r16CloseCircleObstruction ht ht16

end HN8
