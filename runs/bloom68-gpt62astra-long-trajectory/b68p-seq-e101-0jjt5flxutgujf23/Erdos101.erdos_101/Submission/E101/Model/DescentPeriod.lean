import Submission.E101.Model.DescentPeriodMask
import Submission.E101.Model.GaugeChartGeometry

/-! # Zero-deficit period endpoint on the actual retained drawing

`S.algebraicPeriods_of_framesParent` returns precisely the period hypothesis
of `Periods.postCritical_thinning`. The frame is for restrictions of the
original parent. No assertion about the full kernel of the mask is needed.
`algebraicPeriods_of_parentSpace_le` also works with a merely pathwise
existential mask. For numerical descent use `algebraicPeriods_of_deficit_zero`.

With kernel prerequisites built:
```
./build.sh E101/Model/DescentPeriod{Mask,,Audit}
```
-/
namespace E101.Model.GaugeSetup
open Process Stationary MeasureTheory E101.Bundle E101.Gauge Motion
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X P : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b} (S : GaugeSetup D M φ)

omit [IsProbabilityMeasure μ] in
include S in
/-- Reroot normal affinity, which `S.affine` only states at the origin.
One conull event works at every true site of a sample. -/
theorem ae_affineFlags : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → ∃ U B : Coeff b, ∀ k : Role,
    paddedFeature M φ z (p,k) = B - (X z).vel (p,k) • U := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  apply ae_all_iff.mpr; intro p
  filter_upwards [(measurePreserving_vadd p μ).quasiMeasurePreserving.ae S.affine,D.equivariant p,M.covariant p]
    with z ha hx hm hp
  obtain ⟨U,B,h⟩ := ha (show (X (p +ᵥ z)).live 0 = true by simpa [hx] using hp)
  refine ⟨U,B,fun k => ?_⟩
  simpa [paddedFeature,hp,StaticMarks.code,hm 0 k (by simpa using hp),hx,Code.moveFlag] using h k

/-- Frame-free endpoint for the actual restriction space. The bits need not
imply liveness in `P`. Neither the mask, the polynomial for a parent motion,
nor the validity proof `V` is chosen measurably. Symbol, all-time reading and
row tests are simultaneous. -/
theorem algebraicPeriods_of_parentSpace_le (hg : 0 < gap) (vp : ∀ᵐ z ∂μ, Valid gap (P z))
    (mask : ∀ᵐ z ∂μ, ∃ bits : Keep.Bits, X z = (P z).mask bits)
    (incl : ∀ᵐ z ∂μ, parentSpace (P z) (X z) ≤ S.gens.space z) :
    ∀ᵐ z ∂μ, ∀ V : Valid gap (X z), Periods.AlgebraicPeriods (X z) V hg := by
  filter_upwards [vp,mask,incl,S.ae_symbols,S.ae_reads,S.ae_affineFlags,M.named]
    with z hP hmask hG sym read rows names V
  obtain ⟨bits,hx⟩ := hmask
  refine DescentPeriod.algebraicPeriods_of_flagProfiles hP bits hx V hg (paddedFeature M φ z) ?_ rows ?_
  · rintro ⟨p,i⟩ ⟨q,j⟩ he
    obtain rfl : i = j := V.role_of_same hg he
    obtain ⟨hp,hq,_,_⟩ := V.same_data he
    simp only [paddedFeature,hp,hq,if_true,names p q i he]
  · intro w hw
    let u := retain (liveSlots (X z)) w
    have hu : u ∈ parentSpace (P z) (X z) := ⟨w,hw,rfl⟩
    have mem : u ∈ S.gens.space z := hG hu
    rw [S.gens_space] at mem
    obtain ⟨Q,hQ⟩ := mem
    refine ⟨Q.val,fun i _ => sym Q i,fun i hi t => ?_⟩
    have slot (d : Fin 2) : S.subst z Q (i,d) = w (i,d) := by
      simpa only [u,retain_apply,liveSlots,hi,if_true] using congrFun hQ (i,d)
    simpa only [slot] using read Q i t

/-- The framed endpoint. The parent need only be valid a.e.; if it is itself
an `IsDrawing`, pass `parent.valid`. The frame is for `P` read on `X.live`,
whereas the mark law and gauge setup are on `X`. -/
theorem algebraicPeriods_of_framesParent (hg : 0 < gap) (vp : ∀ᵐ z ∂μ, Valid gap (P z))
    (bits : Ω → Keep.Bits) (mask : ∀ᵐ z ∂μ, X z = (P z).mask (bits z))
    (U : ProfileFrame Ω r) (frame : U.FramesParent μ P X)
    (incl : ∀ᵐ z ∂μ, LinearMap.range (U.synth z) ≤ S.gens.space z) :
    ∀ᵐ z ∂μ, ∀ V : Valid gap (X z), Periods.AlgebraicPeriods (X z) V hg :=
  S.algebraicPeriods_of_parentSpace_le hg vp (mask.mono fun z h => ⟨bits z,h⟩)
    ((frame.and incl).mono fun _ ⟨hf,hgauge⟩ => hf.2.ge.trans hgauge)

/-- Numerical zero-deficit version. The tracked range is finite dimensional
as an image of the coefficient frame; no finite-dimensional parent is assumed. -/
theorem algebraicPeriods_of_deficit_zero (hg : 0 < gap) (vp : ∀ᵐ z ∂μ, Valid gap (P z))
    (bits : Ω → Keep.Bits) (mask : ∀ᵐ z ∂μ, X z = (P z).mask (bits z))
    (U : ProfileFrame Ω r) (frame : U.FramesParent μ P X)
    (zero : ∀ᵐ z ∂μ, deficit (LinearMap.range (U.synth z)) (S.gens.space z) = 0) :
    ∀ᵐ z ∂μ, ∀ V : Valid gap (X z), Periods.AlgebraicPeriods (X z) V hg :=
  S.algebraicPeriods_of_framesParent hg vp bits mask U frame (zero.mono fun _ h => (deficit_zero_iff ..).mp h)

end
end E101.Model.GaugeSetup
