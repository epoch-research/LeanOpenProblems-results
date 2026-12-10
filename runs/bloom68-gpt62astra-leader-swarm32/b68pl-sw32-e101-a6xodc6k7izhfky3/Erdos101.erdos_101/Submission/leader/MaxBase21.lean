import Mathlib

/-! Raw interface to the centered-square and one-sided uniform maximal
estimates (SquareErgodic15 and Bilateral15). -/
namespace Erdos101.Seed.Ordinal
open MeasureTheory Filter
open scoped Topology
noncomputable section

structure MaxBounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (shift : ℤ × ℤ → Ω → Ω) : Prop where
  grid (f : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (f k)) (hi : ∀ k, Integrable (f k) μ) (hp : ∀ k, 0 ≤ f k)
      (ha : Antitone f) (hc : Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ,
      (∑ z ∈ (Finset.Icc (-(n:ℤ)-1) (n:ℤ) ×ˢ Finset.Icc (-(n:ℤ)-1) (n:ℤ)), f k (shift z x))/(4*((n:ℝ)+1)^2) < δ
  leaf (V : Ω → Ω) (hV : MeasurePreserving V μ μ) (f : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (f k))
      (hi : ∀ k, Integrable (f k) μ) (hp : ∀ k, 0 ≤ f k) (ha : Antitone f)
      (hc : Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, birkhoffAverage ℝ V (f k) (n+1) x < δ

end
end Erdos101.Seed.Ordinal
