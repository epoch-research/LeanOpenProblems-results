import Mathlib

namespace HNBridge
open MeasureTheory Set Filter
open scoped ENNReal

/-- Averaging with respect to the step law. -/
noncomputable def avg (μ : Measure ℂ) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  ∫ u, f (x+u) ∂μ

/-- Distribution of the sum of two independent steps. -/
noncomputable def doubleLaw (μ : Measure ℂ) : Measure ℂ :=
  (μ.prod μ).map (fun p : ℂ × ℂ ↦ p.1 + p.2)

/-- A coloring that is proper almost everywhere with a random step. -/
def AELegal (μ : Measure ℂ) (c : ℂ → Fin 5) : Prop :=
  ∀ᵐ x ∂volume, ∀ᵐ d ∂μ, c x ≠ c (x + d)

/-- Basic geometric and measure properties of a symmetric circle law. -/
structure StepLaw (μ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  negpres : MeasurePreserving (fun z : ℂ ↦ -z) μ μ
  on_unit : ∀ᵐ z ∂μ, ‖z‖ = 1
  support_unit : ∀ z : ℂ, ‖z‖ = 1 → z ∈ μ.support
  ac : doubleLaw μ ≪ (volume : Measure ℂ)

/-- A Borel coloring with zero pair overlap for each fixed unit step. -/
def HasZeroFive : Prop := ∃ c : ℂ → Fin 5, Measurable c ∧
  ∀ d : ℂ, ‖d‖ = 1 → ∀ᵐ x ∂volume, c x ≠ c (x+d)

/-- Relative complement of the unit neighborhood. -/
def halo (W : Set ℂ) : Set ℂ := {x | ∃ y ∈ W, ‖y - x‖ = 1}

end HNBridge
