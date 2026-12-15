import Mathlib

/-!
# A map from a torus to three-dimensional space

We work in radians. In the last two coordinates (identified with the complex plane) we add
circles of rapidly decreasing radii `d i ^ 2`. In the first coordinate we include pairwise
correction terms. For each pair of indices it is important to use the **smaller** of the two
coefficients `d i * d j ^ 2` and `d j * d i ^ 2`. See `Submission.Curvature`.
-/

namespace E138
open Finset Real

noncomputable section

variable {D : ℕ}

def height (d x : Fin D → ℝ) : ℝ :=
  ∑ i, ∑ j, d i * d j ^ 2 * (if i < j then cos (x i - x j) else 0)

def torusMap (d x : Fin D → ℝ) : Fin 3 → ℝ :=
  ![height d x, ∑ i, d i ^ 2 * cos (x i), ∑ i, d i ^ 2 * sin (x i)]

/-- Periodicity in each of the input variables. -/
theorem torusMap_periodic (d x y : Fin D → ℝ) (h : ∀ i, ∃ z : ℤ, y i = x i + z * (2 * π)) :
    torusMap d y = torusMap d x := by
  choose z hz using h
  have hsub (i j : Fin D) : cos (y i - y j) = cos (x i - x j) := by
    rw [hz i, hz j,
      show x i + z i * (2 * π) - (x j + z j * (2 * π)) =
          x i - x j + ((z i - z j : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      cos_add_int_mul_two_pi]
  simp only [torusMap, height, hsub]
  simp only [hz, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

end
end E138
