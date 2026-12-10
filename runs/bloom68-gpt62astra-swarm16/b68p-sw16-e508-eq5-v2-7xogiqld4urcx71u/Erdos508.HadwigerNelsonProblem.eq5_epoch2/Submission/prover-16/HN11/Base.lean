import Mathlib
import Submission.HN8.Window

namespace HN11
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal Pointwise

/-- The subset consisting of those members which have Lebesgue density one. -/
def core (A : Set ℂ) : Set ℂ :=
  {x ∈ A | Tendsto (fun r : ℝ => volume (A ∩ closedBall x r) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 1)}

theorem core_subset (A : Set ℂ) : core A ⊆ A := fun _ h => h.1

theorem core_ae {A : Set ℂ} (h : MeasurableSet A) : core A =ᵐ[volume] A := by
  have hp := (ae_restrict_iff' h).mp (Besicovitch.ae_tendsto_measure_inter_div volume A)
  filter_upwards [hp] with x hx
  apply propext
  exact ⟨fun h => h.1, fun ha => ⟨ha,hx ha⟩⟩

/-- A bad projective set of directions witnessed as a homogeneous cone of
positive area, disallowing all differences between density-one points. -/
def BadCone (A B : Set ℂ) : Prop := ∃ T : Set ℂ, MeasurableSet T ∧ volume T ≠ 0 ∧
  (∀ r : ℝ, r ≠ 0 → ∀ z : ℂ, r • z ∈ T ↔ z ∈ T) ∧
  (∀ a ∈ core A, ∀ b ∈ core B, b - a ∉ T)

end HN11
