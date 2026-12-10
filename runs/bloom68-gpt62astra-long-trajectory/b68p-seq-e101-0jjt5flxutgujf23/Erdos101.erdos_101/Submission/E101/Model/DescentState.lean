import Submission.E101.Model.Carrier
import Submission.E101.Model.DescentPeriod

/-! # Finite descent for a fixed parent and changing measured readings

The parent need not be a function of the active factor. Its surviving
profiles are always restrictions from the same parent in the sample.
`State` permits changes of probability base and of the mark alphabet.
-/
namespace E101.Model.Descent
open Process Stationary MeasureTheory E101.Bundle Function
noncomputable section

/-- Composing successive masks leaves *all* tests involving a retained pair unchanged. -/
theorem mask_mask (x : Code) (b c : Keep.Bits) :
    (x.mask b).mask c = x.mask (fun p => c p && b p) := by
  apply Prod.ext
  · funext p; simp only [Code.mask,Code.live,Bool.and_assoc]
  · funext i; simp only [Code.mask,Code.same,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

/-- State of the descent. The full parent is `P`; only `X` is used for
row sampling. The frame tracks the true image of restrictions, not the
space of solutions when forgetting parent equations. -/
structure State (gap : ℝ) where
  Base : Type
  [ms : MeasurableSpace Base]
  [std : StandardBorelSpace Base]
  [action : AddAction Cell Base]
  [mact : MeasurableConstVAdd Cell Base]
  prob : ProbabilityMeasure Base
  P : Base → Code
  X : Base → Code
  valid : ∀ᵐ z ∂(prob : Measure Base), Valid gap (P z)
  D : IsDrawing (prob : Measure Base) gap X
  bits : Base → Keep.Bits
  mask : ∀ᵐ z ∂(prob : Measure Base), X z = (P z).mask (bits z)
  r : ℕ
  U : ProfileFrame Base r
  frame : U.FramesParent (prob : Measure Base) P X
  A : Role → Type
  [amt : ∀ i, MeasurableSpace (A i)]
  [atop : ∀ i, TopologicalSpace (A i)]
  [apolish : ∀ i, PolishSpace (A i)]
  [aborel : ∀ i, BorelSpace (A i)]
  M : StaticMarks (prob : Measure Base) X A
  b : ℕ
  φ : ∀ i, A i → Coeff b
  S : GaugeSetup D M φ
  carriers : PureCarriers S.law

attribute [instance] State.ms State.std State.action State.mact State.amt State.atop State.apolish State.aborel
variable {gap : ℝ}
namespace State
variable (s : State gap)
abbrev law := (s.prob : Measure s.Base)
abbrev space (z : s.Base) := LinearMap.range (s.U.synth z)
abbrev loss (z : s.Base) := deficit (s.space z) (s.S.gens.space z)
def Bounded (n : ℕ) := ∀ᵐ z ∂s.law, s.loss z ≤ n

theorem bounded : s.Bounded s.r := .of_forall fun z => (deficit_le ..).trans <|
  (LinearMap.finrank_range_le (s.U.synth z)).trans_eq (Module.finrank_fin_fun ℝ)

theorem physical (hg : 0 < gap) : s.U.Physical s.law s.X :=
  s.U.physical_of_framesParent s.D hg s.frame s.bits s.mask

end State

/-- Establish the initial state from the bounded-rank crop of the active drawing. -/
theorem exists_state {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω]
    [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → Code}
    (D : IsDrawing μ gap P) (hg : 0 < gap) : Nonempty (State gap) := by
  obtain ⟨ν,_,parent,thin,r,_,U,frame,_⟩ := exists_framed_extension D hg
  let X (z : Ω × Keep.Bits) := (P z.1).mask z.2
  let m := (ν : Measure (Ω × Keep.Bits))
  change IsDrawing m gap X at thin
  obtain ⟨J,port,H,⟨pure⟩,_,_⟩ := exists_initial_carriers thin hg
  have equiv (g : Cell) : ∀ᵐ z ∂m, J.bits (X (g +ᵥ z)) = Keep.shift g (J.bits (X z)) :=
    (thin.equivariant g).mono fun z h => by rw [h,J.bits_shift]
  obtain ⟨_,_,U₁,f₁⟩ := U.exists_mask_parent thin.erg frame (J.bits ∘ X) (J.measurable_bits.comp thin.measurable) equiv
  obtain ⟨_,_,U₂,f₂⟩ := U₁.exists_mask_parent port.erg f₁ H.bits H.meas H.equivariant
  let M := initialMarks J port
  let S := H.setup M (fun _ => Prod.snd) (fun _ => measurable_snd) (affine_initialMarks J port)
  exact ⟨{ Base := Ω × Keep.Bits, prob := ν, P := P ∘ Prod.fst, valid := parent.valid,
           X := H.Y, D := H.drawing, bits := fun z p => H.bits z p && (J.bits (X z) p && z.2 p),
           mask := .of_forall fun z => (congrArg (·.mask (H.bits z)) (mask_mask (P z.1) z.2 (J.bits (X z)))).trans (mask_mask ..),
           r := _, U := U₂, frame := f₂, A := fun i => J.Carrier i × Coeff 2,
           M := H.marks M, b := _, φ := _, S := S, carriers := pure }⟩

end
end E101.Model.Descent
