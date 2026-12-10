import Mathlib
import Submission.R5Core

/-! Definitions for thin circular and flat line averages in unnormalized radian measure. -/
noncomputable section
namespace HNFixedRadon
open Set MeasureTheory

/-- Complex unit of angle `a` in radians. -/
def cis (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

def angleSet : Set ℝ := Ioc (-Real.pi) Real.pi

/-- `p.1` is angle, `p.2` is signed (rescaled) radial displacement. -/
def curved (ε : ℝ) (f : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ε⁻¹ * ∫ a in angleSet, f (((((1 + ε * p.2 : ℝ) : ℂ) * cis p.1) - cis a) / (ε : ℂ))

def flat (f : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s : ℝ, f (cis p.1 * ((p.2 : ℂ) - Complex.I * (s : ℂ)))

def cylinder (R : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict angleSet).prod (volume.restrict (Icc (-R) R))

end HNFixedRadon
