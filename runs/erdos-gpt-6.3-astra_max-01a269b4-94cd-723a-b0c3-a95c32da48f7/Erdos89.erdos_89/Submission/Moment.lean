import Submission.Coupling
/-! # A moment bound on the uniform distance distribution -/
open EuclideanGeometry Finset

theorem Erdos89.Critical.second_moment {P : Finset ℝ²} (h : Erdos89.Critical P) (o : ℝ²) :
    (#P : ℝ) * (∑ d ∈ distanceSet P, d ^ 2) ≤
      4 * (distinctDistances P : ℝ) * ∑ p ∈ P, dist p o ^ 2 := by
  have ha : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (-2 : ℝ) * dist p o ^ 2 + -2 * dist q o ^ 2 ≤ -(dist p q ^ 2) := by
    intro p _ q _ _
    have ht : dist p q ≤ dist p o + dist q o := dist_triangle_right p q o
    nlinarith [sq_nonneg (dist p o - dist q o), pow_le_pow_left₀ dist_nonneg ht 2]
  have hm := h.sum_edge_bound (fun p => -2 * dist p o ^ 2) (fun d => -(d ^ 2)) ha
  rw [← mul_sum, sum_neg_distrib] at hm
  linarith
