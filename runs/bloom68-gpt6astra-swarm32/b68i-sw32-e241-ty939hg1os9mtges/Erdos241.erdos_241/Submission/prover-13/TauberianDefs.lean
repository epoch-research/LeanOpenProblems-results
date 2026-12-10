import Mathlib

open Filter Topology MeasureTheory

namespace PrimeProximity

noncomputable def movingAverage (u k : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ v : ℝ, u (T + v) * k v

/-- Exact interface for the monotonic squeeze. -/
def ConcentratedMovingAverages (u : ℝ → ℝ) : Prop :=
  ∀ (δ τ : ℝ), 0 < δ → 0 < τ →
    ∃ k : ℝ → ℝ,
      Integrable k ∧ (∀ v, 0 ≤ k v) ∧ (∫ v : ℝ, k v) = 1 ∧
      (∫ v : ℝ in (Set.Icc (-δ) δ)ᶜ, k v) < τ ∧
      Tendsto (movingAverage u k) atTop (𝓝 1)

end PrimeProximity
