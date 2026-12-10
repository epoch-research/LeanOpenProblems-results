import Submission.HN.BochnerO0

open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace HNFormal.ArchProject

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def cutLp {s : Set Ω} (hs : MeasurableSet s) (f : Ω → ℂ) (hf : MemLp f 2 μ) : Lp ℂ 2 μ :=
  (hf.indicator hs).toLp _

lemma cutLp_ae {s : Set Ω} (hs : MeasurableSet s) (f : Ω → ℂ) (hf : MemLp f 2 μ) :
    ⇑(cutLp μ hs f hf) =ᵐ[μ] s.indicator f := (hf.indicator hs).coeFn_toLp

lemma inner_cutLp {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (f g : Ω → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (cutLp μ hs f hf) (cutLp μ ht g hg) = ∫ w in s ∩ t, inner ℂ (f w) (g w) ∂μ := by
  classical
  rw [L2.inner_def, ← integral_indicator (hs.inter ht)]
  apply integral_congr_ae
  filter_upwards [cutLp_ae μ hs f hf, cutLp_ae μ ht g hg] with w hwf hwg
  rw [hwf, hwg]
  by_cases h₁ : w ∈ s <;> by_cases h₂ : w ∈ t <;> simp [h₁, h₂]

/-- Bounded pointwise convergence on a finite measure space, in `L²` after a fixed cut. -/
lemma continuous_cutLp [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    (F : ℂ → Ω → ℂ) (hm : ∀ z, MemLp (F z) 2 μ) (hb : ∀ z w, ‖F z w‖ ≤ 1)
    (hc : ∀ w, Continuous (fun z ↦ F z w)) :
    Continuous (fun z ↦ cutLp μ hs (F z) (hm z)) := by
  classical
  apply SeqContinuous.continuous
  intro u z hu
  let G (z : ℂ) := s.indicator (F z)
  have hG (z : ℂ) : MemLp (G z) 2 μ := (hm z).indicator hs
  change Tendsto (fun n ↦ (hG (u n)).toLp _) atTop (𝓝 ((hG z).toLp _))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  apply tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) (fun n ↦ (hG (u n)).1) (hG z)
  · have h₁ : UnifIntegrable (fun (_ : ℕ) (_ : Ω) ↦ (1:ℂ)) 2 μ :=
      unifIntegrable_const (by norm_num) (by norm_num) (memLp_const _)
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := h₁ hε
    refine ⟨δ,hδ,fun n t ht hμt ↦ (eLpNorm_mono ?_).trans (h n t ht hμt)⟩
    intro w
    by_cases ht' : w ∈ t <;> by_cases hs' : w ∈ s <;> simp [ht', hs', G, hb]
  · apply ae_of_all
    intro w
    by_cases hw : w ∈ s
    · simpa [G, hw, Function.comp_def] using ((hc w).tendsto z).comp hu
    · simp [G, hw]

end HNFormal.ArchProject
