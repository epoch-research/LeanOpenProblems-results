import Submission.HNSix.InvariantLaw
import Submission.HNSix.Rep
import Mathlib.MeasureTheory.Function.L2Space

namespace HNSix
open MeasureTheory
open scoped ENNReal
abbrev ColorL2 (μ : Measure ProperColoring) := Lp ℝ 2 μ

/-- A continuous assignment of simplex weights in L² of the invariant law. -/
structure WeightField (μ : Measure ProperColoring) where
  W : Hue → ℂ → ColorL2 μ
  cont : ∀ i, Continuous (W i)
  pos : ∀ i z, ∀ᵐ ω ∂μ, 0 ≤ W i z ω
  sum_one : ∀ z, ∀ᵐ ω ∂μ, ∑ i, W i z ω = 1
  orth : ∀ i x y, dist x y = 1 → inner ℝ (W i x) (W i y) = 0
end HNSix
