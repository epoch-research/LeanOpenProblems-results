import Submission.E66WorldLaw
import Submission.NearTailGate

/-! # Combining the estimates for balanced and unbalanced summands -/

namespace Erdos66
open Filter MeasureTheory AdditiveCombinatorics Real NearTailGate
open scoped Topology Sampler

/-- A decomposition with almost surely negligible far part and asymptotically
logarithmic near part suffices. The same sampled set is used on every band. -/
theorem exists_set_of_window_estimates (G : World) (core : ℕ → ℕ → G.Ω → ℝ)
    (near : ∀ᵐ ω ∂G.μ, SmallBand (fun j n ↦ core j n ω - log n))
    (far : ∀ᵐ ω ∂G.μ, SmallBand (fun j n ↦ (sumRep (G.A ω) n : ℝ) - core j n ω)) :
    ∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ)/log n) atTop (𝓝 1) := by
  obtain ⟨ω,hω₁,hω₂⟩ := (near.and far).exists
  refine ⟨G.A ω, SmallBand.tendsto_ratio ?_⟩
  intro ε hε
  filter_upwards [hω₁ (ε/2) (half_pos hε), hω₂ (ε/2) (half_pos hε)] with j hn hf n hb
  have h₁ := abs_le.mp (hn n hb)
  have h₂ := abs_le.mp (hf n hb)
  rw [one_mul, abs_le]; constructor <;> linarith

end Erdos66
