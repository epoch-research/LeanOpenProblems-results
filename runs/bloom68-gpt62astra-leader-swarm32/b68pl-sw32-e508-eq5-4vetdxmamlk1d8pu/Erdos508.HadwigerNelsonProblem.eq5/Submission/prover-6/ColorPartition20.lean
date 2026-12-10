import Submission.ColorLaw10
import Submission.PositiveProjection20

/-! The projection of the coordinate functions of a stationary coloring onto
its continuous part is a positive partition of unity. The only spectral
input is the projected equal-color coefficient at algebraic unit shifts. -/
noncomputable section
namespace HN.ColorLawData
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

variable {A Ω : Type*} [NormedField A] [MeasurableSpace Ω] {k : ℕ}
  {μ : Measure Ω} [IsFiniteMeasure μ] (D : ColorLawData A k μ)

/-- Exactly the vector data needed by `HN.AE24.extend_parts` after taking
`A = algebraicClosure ℚ ℂ`. -/
def HasContinuousPartition : Prop :=
  ∃ g : Fin k → Lp ℝ 2 μ, (∀ i, ContinuousAt (fun z : A => D.T z (g i)) 0) ∧
    (∀ i z, 0 ≤ D.T z (g i)) ∧
    (∀ z, (∑ i, D.T z (g i)) = Lp.const 2 μ (1 : ℝ)) ∧
    (∀ u : A, ‖u‖ = 1 → ∀ i, inner ℝ (g i) (D.T u (g i)) = 0)

/-- Turn the projected-coefficient identity into a continuous fractional partition. -/
theorem continuous_partition_of_coeff (V : Submodule ℝ (Lp ℝ 2 μ))
    [V.HasOrthogonalProjection]
    (hV : ∀ f, f ∈ V ↔ Continuous (fun z => D.T z f))
    (coeff : ∀ (i : Fin k) (u : A), ‖u‖ = 1 →
      inner ℝ (V.starProjection (D.coord 0 i)) (D.T u (V.starProjection (D.coord 0 i))) =
        inner ℝ (D.coord 0 i) (D.T u (D.coord 0 i))) :
    D.HasContinuousPartition := by
  have hp : ∀ f ∈ V, Lp.posPart f ∈ V :=
    posPart_mem_continuous_subspace V (fun z f => D.T z f) hV D.T_posPart
  have hOne : Lp.const 2 μ (1 : ℝ) ∈ V := (hV _).mpr (by simpa only [D.T_const] using
    (continuous_const (X := A) (y := Lp.const 2 μ (1 : ℝ))))
  obtain ⟨hs,hn⟩ := l2_project_partition (D.coord 0) V hp (D.coord_nonneg 0)
    (Lp.const 2 μ (1 : ℝ)) (D.coord_sum 0) hOne
  refine ⟨fun i => V.starProjection (D.coord 0 i), fun i =>
    ((hV _).mp (V.starProjection_apply_mem _)).continuousAt,
    fun i z => D.T_nonneg z (hn i).1, ?_, ?_⟩
  · intro z
    rw [← map_sum, hs, D.T_const]
  · intro u hu i
    exact (coeff i u hu).trans (D.inner_root_unit u hu i)

end HN.ColorLawData
