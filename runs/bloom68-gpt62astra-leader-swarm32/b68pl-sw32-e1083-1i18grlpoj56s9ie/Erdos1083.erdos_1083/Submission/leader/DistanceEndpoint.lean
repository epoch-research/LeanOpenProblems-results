import Submission.GridUpper
import Submission.Growth
import Submission.EuclideanBase
import Submission.SphericalBase

/-! # Exact exponent endpoint of the simultaneous dimension induction -/

open Filter
open scoped EuclideanGeometry

namespace Erdos1083.DistanceEndpoint

/-- The induction starts with unconditional planar and spherical bounds. -/
theorem base : DimensionCap.Euclidean 2 ∧ DimensionCap.Spherical 2 :=
  ⟨EuclideanBase.euclidean_two, SphericalBase.spherical_two⟩

/-- The logarithmic-asymptotic assertion follows from the uniform finite-configuration
estimate in this same dimension, with the opposite inequality realized by the integer lattice. -/
theorem exponent_of_cap {d : ℕ} (hd : 0 < d) (h : DimensionCap.Euclidean d) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (minimalDistinctDistances (ℝ^d) n : ℝ) = (n:ℝ)^((2:ℝ)/(d:ℝ)-o n) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  exact (minimalDistinctDistances_rpow_iff (Eventually.of_forall fun _ => minimalDistinctDistances_rpow_upper hd)).mpr
    (DimensionCap.Euclidean.eventual_lower hd h)

/-- Top-level endpoint with the literal target assertion. Only the actual spatial
and higher-dimensional uniform estimates remain as hypotheses. -/
theorem of_dimension_steps
    (hE3 : DimensionCap.Euclidean 3) (hS3 : DimensionCap.Spherical 3)
    (hE : ∀ d : ℕ, 4 ≤ d → (∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j) →
      DimensionCap.Euclidean d)
    (hS : ∀ d : ℕ, 4 ≤ d → (∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j) →
      DimensionCap.Spherical d) :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) := by
  intro d hd
  apply exponent_of_cap (by omega)
  exact (DimensionCap.simultaneous base ⟨hE3,hS3⟩ (fun k hk ih => ⟨hE k hk ih,hS k hk ih⟩) d (by omega)).1

end Erdos1083.DistanceEndpoint
