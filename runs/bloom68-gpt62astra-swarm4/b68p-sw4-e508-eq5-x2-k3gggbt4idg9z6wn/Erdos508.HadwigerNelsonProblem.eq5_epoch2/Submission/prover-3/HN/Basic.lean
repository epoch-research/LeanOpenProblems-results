import Mathlib

namespace HN
open Metric Set Filter MeasureTheory
open scoped Topology ENNReal

abbrev Plane := ℂ
abbrev Ink := Fin 5

/-- Area fraction of a color set in one closed disk. -/
noncomputable def mass (A : Set Plane) (x : Plane) (r : ℝ) : ℝ :=
  volume.real (A ∩ closedBall x r) / volume.real (closedBall x r)

/-- Pointwise independence, not a condition on almost all pairs. -/
def Independent (A : Set Plane) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → dist x y ≠ 1

end HN
