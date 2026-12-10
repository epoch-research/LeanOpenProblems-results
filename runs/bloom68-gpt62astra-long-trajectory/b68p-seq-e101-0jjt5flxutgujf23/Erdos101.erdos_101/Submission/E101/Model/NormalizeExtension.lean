import Submission.E101.Model.NormalizeLaw
import Submission.E101.Model.NormalizeVector

/-! # Calibration of a stationary profile line -/
namespace E101.Model
open Process E101.Bundle Stationary Radial MeasureTheory Normalize Function
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {r : ℕ}

/-- On a standard Borel ergodic extension over `μ`, a finite **vector** on the
specified profile line with exactly transported coefficients and named static
wire values. A normalized direction suffices; in fact its norm need not be
one. There is no boundedness, moment, sign or Borel-multiplier hypothesis.
The first projection intertwines the skew shifts everywhere. -/
theorem exists_normalized (D : IsDrawing μ gap X) (hg : 0 < gap) (F : ProfileFrame Ω r) (phys : F.Physical μ X)
    (inj : ∀ᵐ z ∂μ, Injective (F.synth z)) (c : Ω → Vec r) (hc : Measurable c) (nz : ∀ᵐ z ∂μ, c z ≠ 0)
    (line : ∀ g : Cell, ∀ᵐ z ∂μ, ∃ a : ℝ, a ≠ 0 ∧ F.T g z (c z) = a • c (g +ᵥ z)) :
    ∃ L : LineScale μ F c, ∃ ν : ProbabilityMeasure (Ω × Fiber ℝ), Normalized X gap L ν := by
  obtain ⟨L⟩ := exists_lineScale D.erg hc nz line
  obtain ⟨W⟩ := exists_sourceWitness D hg phys hc nz inj L
  obtain ⟨ν,law⟩ := W.exists_finiteLaw D.erg
  exact ⟨L,ν,law.normalized D phys hc nz inj⟩

end
end E101.Model
