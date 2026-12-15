import Submission.GPY.VerticalKernel

/-!
# Finite bilinear integral interchange

A finite bilinear sum of products of integrable functions can be integrated
termwise in each variable.  This lemma requires no two-variable infinite
series or unproved Fubini assumptions, and is useful for the exact GPY
finite Euler-product representation.
-/

open Complex Filter Set MeasureTheory Real Finset
open scoped Topology BigOperators
namespace GPY.FiniteIntegral

/-- Two iterated integrals distribute over a finite bilinear sum. -/
theorem double_finite (D E : Finset ℕ) (f g : ℕ → ℝ → ℂ) (a : ℕ → ℕ → ℂ)
    (hf : ∀ d ∈ D, Integrable (f d)) (hg : ∀ e ∈ E, Integrable (g e)) :
    (∫ t : ℝ, ∫ u : ℝ, ∑ d ∈ D, ∑ e ∈ E, a d e * f d t * g e u) =
      ∑ d ∈ D, ∑ e ∈ E, a d e * (∫ t : ℝ, f d t) * (∫ u : ℝ, g e u) := by
  classical
  have hinter : ∀ t : ℝ, (∫ u : ℝ, ∑ d ∈ D, ∑ e ∈ E, a d e * f d t * g e u) =
      ∑ d ∈ D, ∑ e ∈ E, (a d e * f d t) * (∫ u : ℝ, g e u) := by
    intro t
    rw [integral_finsetSum D]
    · apply Finset.sum_congr rfl
      intro d hd
      rw [integral_finsetSum E]
      · apply Finset.sum_congr rfl
        intro e he
        exact integral_const_mul _ _
      · intro e he
        exact (hg e he).const_mul _
    · intro d hd
      apply integrable_finsetSum
      intro e he
      exact (hg e he).const_mul _
  simp_rw [hinter]
  rw [integral_finsetSum D]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [integral_finsetSum E]
    · apply Finset.sum_congr rfl
      intro e he
      rw [integral_mul_const, integral_const_mul]
    · intro e he
      exact ((hf d hd).const_mul _).mul_const _
  · intro d hd
    apply integrable_finsetSum
    intro e he
    exact ((hf d hd).const_mul _).mul_const _

#print axioms double_finite
end GPY.FiniteIntegral
