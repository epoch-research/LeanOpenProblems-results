import Submission.FrameErgodic3
import Submission.FlexSeed3
import Submission.NumericalCut1
/-! # Remove the ergodic bounded frame in the unrestricted velocity conclusion
-/
noncomputable section
namespace Unframe3
open Erdos101.Ordinary29 E101RigidityTarget1 FrameErgodic3 FlexOrdinary3 FlexNamed3 MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem ae_fst_iff [StandardBorelSpace Y] [Nonempty Y] {μ : Measure X} {ν : Measure (X × Y)}
    [IsProbabilityMeasure ν] (hf : MeasurePreserving Prod.fst ν μ) (P : X → Prop) :
    (∀ᵐ z ∂ν, P z.1) ↔ (∀ᵐ x ∂μ, P x) := by
  refine ⟨fun h => ?_, hf.quasiMeasurePreserving.ae⟩
  have hμ : ν.fst = μ := hf.map_eq
  rw [← hμ]
  have he := Measure.ae_ae_of_ae_compProd (p := fun z : X × Y => P z.1)
    ((ν.disintegrate ν.condKernel).symm ▸ h)
  exact he.mono fun _ hz => hz.exists.choose_spec
universe w
variable {Ω : Type w} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [ErgodicVAdd Plane Ω μ]
theorem numerical_of_framed (claim : FramedClaim.{w}) (O : OrdinaryModel (AddMonoidHom.id Plane) μ)
    (hfinite : ∀ᵐ x ∂μ, FiniteDimensional ℝ (activeSpace O.layout x)) {c : ℝ} (hc : 0 < c)
    (hr : ∀ᵐ x ∂μ, healthy O.layout x c) (hd : ∀ᵐ x ∂μ, connected (O.layout.sample x)) :
    AENumerical O := by
  obtain ⟨k,ν,hν,he,N,F,hfst,hl,_,_,_,hc'⟩ := exists_named_frame_plane O hfinite
  let := frameAct O k
  let := hν
  let := he
  have hN : AENumerical N := claim N F (fun g z i _ => hc' g z i) hc
    (hl.symm ▸ (show ∀ᵐ z ∂ν, healthy (pullLayout O.layout measurable_fst) z c from hfst.quasiMeasurePreserving.ae hr))
    (hl.symm ▸ (show ∀ᵐ z ∂ν, connected ((pullLayout O.layout measurable_fst).sample z) from hfst.quasiMeasurePreserving.ae hd))
  apply (ae_fst_iff hfst (fun x => numerical (O.layout.sample x))).mp
  change ∀ᵐ z ∂ν, numerical (N.layout.sample z) at hN
  rw [hl] at hN
  exact hN
theorem numerical_of_ruler (claim : FramedClaim.{w}) (O : OrdinaryModel (AddMonoidHom.id Plane) μ)
    (hruler : ∀ᵐ x ∂μ, ∃ s : Finset (O.layout.line x), ∀ i,
      Erdos101.RulerSeed.Reached s (FlexSeed3.parents (O.layout.sample x)) i) {c : ℝ} (hc : 0 < c)
    (hr : ∀ᵐ x ∂μ, healthy O.layout x c) (hd : ∀ᵐ x ∂μ, connected (O.layout.sample x)) :
    AENumerical O := numerical_of_framed claim O (FlexSeed3.ae_finiteDim_of_seed O.layout hruler) hc hr hd
end Unframe3
