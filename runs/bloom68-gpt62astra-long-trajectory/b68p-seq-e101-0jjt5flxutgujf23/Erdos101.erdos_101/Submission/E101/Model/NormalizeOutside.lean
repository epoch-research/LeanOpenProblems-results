import Submission.E101.Model.NormalizeExtension
import Submission.E101.Model.GaugeChartOutside

/-! # Handoff from the outside-direction extension

The intermediate base is the *whole* ergodic direction extension, not just
the code factor. The second projection choice preserves that intermediate
law, and hence also the original microscopic law. -/
namespace E101.Model
open Process E101.Bundle Stationary MeasureTheory Radial Normalize NormedSpace Function
noncomputable section
variable {Ω Λ : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableSpace Λ] [AddAction Cell Λ] {r : ℕ}

/-- Read the old basis, synthesis and rebase on an extension. No basis is
reconstructed from the extension's random marks. -/
def Normalize.pullFrame (F : ProfileFrame Ω r) (π : Λ → Ω) (hπ : Measurable π)
    (comm : ∀ (g : Cell) z, π (g +ᵥ z) = g +ᵥ π z) : ProfileFrame Λ r where
  synth z := F.synth (π z)
  measurable_eval i j := (F.measurable_eval i j).comp hπ
  T g z := F.T g (π z)
  measurable_T g v j := (F.measurable_T g v j).comp hπ
  zero z := F.zero (π z)
  add g h z v := by rw [comm]; exact F.add g h (π z) v
  shift g z v := by rw [comm]; exact F.shift g (π z) v

variable [MeasurableConstVAdd Cell Ω]

def directionFrame (F : ProfileFrame Ω r) : let _ := directionAction F; ProfileFrame (Ω × Directions r) r :=
  let _ := directionAction F; pullFrame F Prod.fst measurable_fst (fun _ _ => rfl)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b : ℕ} {D : IsDrawing μ gap X}
  {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b} {S : GaugeSetup D M φ} {F : ProfileFrame Ω r}

/-- An actual finite synthesized profile outside the same subgauge, without
requiring a measurable scalar trivialization from the caller. `Normalized`
also provides exact wire and vector transport on the new lattice action. -/
theorem OutsideDirection.exists_normalized [StandardBorelSpace Ω] {η : Measure (Ω × Directions r)}
    [IsProbabilityMeasure η] (H : OutsideDirection S F η) (hg : 0 < gap) (phys : F.Physical μ X)
    (inj : ∀ᵐ z ∂μ, Injective (F.synth z)) : let _ := directionAction F
    let c := fun u : Ω × Directions r => u.2.val
    ∃ L : LineScale η (directionFrame F) c, ∃ ν : ProbabilityMeasure ((Ω × Directions r) × Fiber ℝ),
      Normalized (X ∘ Prod.fst) gap L ν ∧ MeasurePreserving (fun u => u.1.1) (ν : Measure ((Ω × Directions r) × Fiber ℝ)) μ ∧
      ∀ᵐ u ∂(ν : Measure ((Ω × Directions r) × Fiber ℝ)), F.synth u.1.1 (vector c u) ∉ S.gens.space u.1.1 := by
  let _ := directionAction F
  let _ := directionAction_measurable F
  let c (u : Ω × Directions r) := u.2.val
  have π := H.base.quasiMeasurePreserving
  have physical : (directionFrame F).Physical η (X ∘ Prod.fst) := ⟨π.ae phys.named,π.ae phys.compatible,π.ae phys.padded⟩
  have line (g : Cell) : ∀ᵐ u ∂η, ∃ a : ℝ, a ≠ 0 ∧ (directionFrame F).T g u (c u) = a • c (g +ᵥ u) := by
    apply ae_of_all; intro u
    let v := F.T g u.1 u.2.val
    exact ⟨‖v‖,norm_ne_zero_iff.mpr ((F.T g u.1).map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere u.2)),(norm_smul_normalize v).symm⟩
  obtain ⟨L,ν,h⟩ := Model.exists_normalized H.drawing hg (directionFrame F) physical (π.ae inj) c
    (measurable_subtype_coe.comp measurable_snd) (.of_forall fun u => ne_zero_of_mem_unit_sphere u.2) line
  exact ⟨L,ν,h,H.base.comp h.base,h.outside (fun u => S.gens.space u.1) H.outside⟩

end
end E101.Model
