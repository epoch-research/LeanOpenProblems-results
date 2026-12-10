import Submission.E101.Model.GaugeChartFrame
import Submission.E101.Stationary.SceneryInvariant

/-! # The invariant closed-fiber event in a probed scenery -/
namespace E101.Model.GaugeField
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Radial Set Function
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}
  {S : GaugeSetup D M φ} {F : ProfileFrame Ω r} (G : GaugeField S F)

/-- Closed radial gauge image at the observed base point. No constraint on the pair tags. -/
def locus : Set (Ω × Probed r) := {u | u.2.1 ∈ range (G.radial u.1)}

def Inside (κ : Kernel Plane (Ω × Probed r)) : Prop := ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, u ∈ G.locus

theorem mem_locus_iff (u : Ω × Probed r) : u ∈ G.locus ↔ u.2.1.val ∈ LinearMap.range (G.map u.1) := by
  change _ ∈ range _ ↔ _; rw [G.radial_range]; rfl

theorem mem_locus_iff_put_take (u : Ω × Probed r) : u ∈ G.locus ↔ G.radial u.1 (G.radialTake u.1 u.2.1) = u.2.1 :=
  ⟨fun ⟨x,h⟩ => by rw [← h,G.radialTake_left],fun e => ⟨_,e⟩⟩

theorem measurableSet_locus [StandardBorelSpace Ω] : MeasurableSet G.locus := by
  let f (u : Ω × Probed r) : Ω × Fiber (Coeff r) := (u.1,u.2.1)
  have mf : Measurable f := measurable_fst.prodMk measurable_snd.fst
  have H := G.toLinearChart.measurableSet_radialGraph.preimage (f := f) mf
  exact H

theorem ae_locus_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ a, (probedCocycle F).shift g (z,a) ∈ G.locus ↔ (z,a) ∈ G.locus := by
  filter_upwards [G.ae_radial_shift g] with z cov a
  change transport (F.T g z) a.1 ∈ range (G.radial (g +ᵥ z)) ↔ a.1 ∈ range (G.radial z)
  constructor
  · rintro ⟨x,h⟩; obtain ⟨v,rfl⟩ := (transportEquiv (GaugePoly.shift S.codes (g.1,g.2))).surjective x
    exact ⟨v,(transportEquiv (F.T g z)).injective ((cov v).symm.trans h)⟩
  · rintro ⟨x,h⟩; exact ⟨_,(cov x).trans (congrArg (transport (F.T g z)) h)⟩

end
end E101.Model.GaugeField
