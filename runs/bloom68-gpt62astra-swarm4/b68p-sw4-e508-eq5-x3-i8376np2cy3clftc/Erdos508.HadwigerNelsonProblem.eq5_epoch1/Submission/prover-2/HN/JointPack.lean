import Submission.HN.Joint
import Submission.HN.HNM.Basic

/-! # Adapter from O5 to the measurable-to-open reduction in `HNM.Basic` -/

open MeasureTheory Set

noncomputable section
namespace HNFormal.O5

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- A rounded Borel partition is an admissible pack. `HNM.Clear` uses the step-first order. -/
def Rounded.toPack {S : HNM.CircleLaw} {B : Fin k → Set ℂ} (h : Rounded S.σ B) : HNM.Pack S k :=
  ⟨B, h.meas, h.cover, h.step_first⟩

/-- **O5 → HNM**. The negative symmetry, support-positivity and convolution-ac
fields of `CircleLaw` are not needed for rounding; they are used downstream. -/
def pack (S : HNM.CircleLaw) (F : Fin k → ℂ → Lp ℝ 2 ν)
    (hF : ∀ i, Continuous (F i)) (hn : ∀ i x, ∀ᵐ ω ∂ν, 0 ≤ F i x ω)
    (hs : ∀ x, ∑ i, F i x = Lp.const 2 ν (1 : ℝ))
    (ho : ∀ i x u, ‖u‖ = 1 → inner ℝ (F i x) (F i (x + u)) = 0) : HNM.Pack S k :=
  (exists_rounded S.σ S.unit_ae F hF hn hs ho).choose_spec.toPack

/-- Although `HNM.Pack` only records cover and clearance, this particular pack
also has disjoint classes and satisfies the full rounded partition predicate. -/
theorem pack_rounded (S : HNM.CircleLaw) (F : Fin k → ℂ → Lp ℝ 2 ν)
    (hF : ∀ i, Continuous (F i)) (hn : ∀ i x, ∀ᵐ ω ∂ν, 0 ≤ F i x ω)
    (hs : ∀ x, ∑ i, F i x = Lp.const 2 ν (1 : ℝ))
    (ho : ∀ i x u, ‖u‖ = 1 → inner ℝ (F i x) (F i (x + u)) = 0) :
    Rounded S.σ (pack S F hF hn hs ho).A :=
  (exists_rounded S.σ S.unit_ae F hF hn hs ho).choose_spec

end HNFormal.O5
