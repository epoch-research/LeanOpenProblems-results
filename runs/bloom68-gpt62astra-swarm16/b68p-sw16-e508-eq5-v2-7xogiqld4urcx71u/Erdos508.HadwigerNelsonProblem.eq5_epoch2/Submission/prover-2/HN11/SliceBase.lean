import Submission.HN11.Base

namespace HN11
open Set MeasureTheory Metric Complex
open scoped ENNReal Topology
noncomputable def cis (θ : ℝ) : ℂ := exp ((θ:ℂ) * I)
/-- Directed line Radon slice with unnormalized offset/signed-length measures. -/
noncomputable def slice (f : ℂ → ℝ) (θ r : ℝ) : ℝ :=
  ∫ s : ℝ, f (cis θ * ((r:ℂ) + I * (s:ℂ)))
/-- Unnormalized line projection overlap. -/
noncomputable def score (f g : ℂ → ℝ) (θ : ℝ) : ℝ :=
  ∫ r : ℝ, slice f θ r * slice g θ r
/-- Disk-profile support, measurability and bounds. -/
structure DiskFn (f : ℂ → ℝ) : Prop where
  meas : Measurable f
  range' : ∀ z, 0 ≤ f z ∧ f z ≤ 1
  vanish : ∀ z ∉ closedBall (0:ℂ) 1, f z = 0
end HN11
