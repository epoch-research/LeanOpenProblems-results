import Submission.E101.Model.CarrierAdjoin
import Submission.E101.Model.CarrierPorts

/-!
# Positive carrier reduction of an active marked drawing

`exists_carrier_reduction D M φ mφ aff` retains whole rows on the **same**
base and gives the `Model.PureCarriers` required by identification. The mark
spaces and speeds are unchanged. No topology on marks, initial spanning,
nonzero rank, moment of `φ`, or independence of true-row slots is assumed.

* `H : RowMask D` has measurable, equivariant, positive bits; `H.drawing`
  and `H.marks M` are the actual masked drawing and marks. `H.setup` has
  the exact `reducedRowLaw`, including normal affinity and essential spanning.
* The carriers are the images of the individual support-spans. Purification
  minimizes the sum of four dimensions on this base (`exists_subspacePure`).
  `StaticMarks.sup_roleSpan` is the two-speed argument on true rows.
* `recover_reduce` is only on the joint span. `ae_recover_used` reads *all*
  used flags simultaneously; the total feature is still continuous whenever
  the original was. `exists_initial_carriers` starts from speed ports with a
  `port × ℝ²` payload `(1,v)`; `exists_payload_carriers` takes any affine payload.
* `GaugeTransfer.onSymbol` pulls back all six old coefficients by the transpose
  of the readback. `ae_subst` compares actual padded profiles by `Bundle.cut`;
  `ae_cut_le` gives the subspace inclusion. `exists_augmented_carriers` does
  this over a factor for an appended affine scalar **before** compression and
  includes the cut of the old gauge plus the new parallel profile. Its constant
  coefficient witness is `RowMask.cut_coordinate`.

Build with the usual kernel prerequisites compiled:
```
./build.sh E101/Model/Carrier{Mask,Span,Min,Pair,Reduce,Pure,Poly,Codes,Feature,Gauge,Adjoin,Ports,,Audit}
```
-/
namespace E101.Model
open Process Stationary MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]
  {b : ℕ}

/-- Same-law purification with simultaneous linear readback and exact
coefficient/profile transfer. `T.affine` is an `AffineOnRows`, not merely
an identity in an abstract row distribution. -/
theorem exists_carrier_reduction (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (φ : ∀ i, A i → Coeff b)
    (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) : ∃ H : RowMask D,
    let N := H.marks M
    let T := H.setup M φ mφ aff
    let L := N.recover H.drawing φ
    Nonempty (PureCarriers T.law) ∧
      (∀ᵐ z ∂μ, ∀ p i, (H.Y z).live p = true → L (T.law.feature i (N.mark z p i)) = φ i (M.mark z p i)) ∧
      GaugeTransfer H T (M.featureCodes D φ) (GaugeSetup.paddedFeature M φ) L := by
  obtain ⟨H,pure⟩ := exists_pureCarriers D M φ mφ aff
  exact ⟨H,pure,(H.marks M).ae_recover_used H.drawing φ mφ,H.restrictGauge M φ mφ aff⟩

/-- Continuity of both physical code readings for sampler clients. No
continuity of the bit (or continuous action on the base) is required. -/
theorem RowMask.continuous_setup_code {D : IsDrawing μ gap X} (H : RowMask D) (M : StaticMarks μ X A)
    [∀ i, TopologicalSpace (A i)] {φ : ∀ i, A i → Coeff b} (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ)
    (cs : ∀ i, Continuous (M.speed i)) (cf : ∀ i, Continuous (φ i)) (i : Role) :
    let T := H.setup M φ mφ aff
    Continuous fun a => (T.law.speed i a,T.law.feature i a) :=
  (cs i).prodMk ((H.marks M).continuous_reducedFeature H.drawing φ cf i)

end
end E101.Model
