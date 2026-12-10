import Submission.HN.Smoothing
import Submission.HN.Bessel

/-! # Uniform disk energy with circle decay discharged -/

namespace HN
open Transition MeasureTheory Set

/-- The analytic disk-energy input, specialized to the proved Bessel bound. -/
theorem cutWeight_uniform_energy (f : Ink → Plane → ℝ)
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i z, f i z ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : Plane) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ A : Finset Ink, energy (sumMask (cutWeight (fun i ↦ circ (f i) 1) δ) A ∘ rescale x r) ≤
        ENNReal.ofReal M :=
  Smoothing.uniform_mask_energy_of_symbol_bound circleSymbol_bound f hm hf hδ

end HN
