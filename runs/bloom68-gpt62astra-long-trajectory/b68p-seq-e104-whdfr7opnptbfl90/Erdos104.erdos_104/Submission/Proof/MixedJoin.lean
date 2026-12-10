import Submission.Proof.MixedJoinChart
import Submission.Proof.MixedJoinEnvelope
import Submission.Proof.MixedJoinPhysical
import Submission.Proof.HeightCalibrateRetained
import Submission.Proof.FollowForceMixed

/-! # The hereditary one-place join on the actual matched frame

`uniformMixed` gives one function and its little-oh **before** the fields,
frames and readings. `of_reading` applies the same envelope to calibration's
subring reading; it needs no genericity or coordinate-injectivity arguments.
`restriction_le` is the finite arbitrary-sublist version. -/
namespace MixedJoin
noncomputable section
open Research104.VerticalCut Audit104.Height Audit104.FollowForce Finset MinorExtract
open scoped Classical
universe u v i j

/-- The only external counting input. In particular no valuation sparsity
statement and no separate estimate for reciprocal charts is a parameter. -/
theorem envelope_tail (sweep : WindowSweep 2) : Tail envelope.{u,v} :=
  envelope_tail_of_inputs (dedicatedInput_of_windows sweep) (pairInput_of_windows sweep)

open Asymptotics Filter in
theorem envelope_littleO (sweep : WindowSweep 2) :
    envelope.{u,v} =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) := envelope_littleO_of_tail (envelope_tail sweep)

section Frame
variable {F : Type u} {k : Type v} {I : Type i} {E : Type j} [Field F] [Field k] [CharZero k]
  [Algebra k F] {D : Frame I E F}

/-- An arbitrary sublist of the original *sites* at this one place. `U`
may include unused labels; it need not equal any one role's projection. -/
theorem restriction_le (O : Ordinary D) (P : Place k F)
    (sx : Function.Injective fun e ↦ (D.site e).x) (sy : Function.Injective fun e ↦ (D.site e).y)
    (M : Finset E) (U : Finset I) (inc : ∀ e∈M, ∀ z, role D e z ∈ U)
    (mixed : ∀ e∈M, D.T.Mixed (fun (w : Place k F) h p ↦
      w.ord (Audit104.FollowLocal.spoke (D.pin p) (D.site h))) P e) :
    (M.card:ℝ) ≤ envelope.{u,v} U.card := by
  let T := O.table M
  let B := frameBars O M sx sy
  apply le_envelope
  refine ⟨T.restrict T.sites Subset.rfl,O.site_count M,cut_pins O M U inc,
    k,inferInstance,inferInstance,F,inferInstance,inferInstance,P,B.cut T.sites Subset.rfl,?_⟩
  intro h hh
  obtain ⟨e,he,rfl⟩ := mem_image.mp (show h∈M.image O.key from hh)
  change ¬(B.order _ (O.key e) 0 = B.order _ (O.key e) 1 ∧ B.order _ (O.key e) 1 = B.order _ (O.key e) 2)
  simpa only [B,frame_order P O he,Nonconstant] using (show Nonconstant (fun z ↦
    P.ord (Audit104.FollowLocal.spoke (D.pin (role D e z)) (D.site e))) from mixed e he)

/-- Separation is used on the field functions within each kind and axis;
never on residue coordinates. This form even allows an independent ordinary
realization, if both exact site coordinates are separately injective. -/
theorem of_separated [Fintype E] (O : Ordinary D)
    (sx : Function.Injective fun e ↦ (D.site e).x) (sy : Function.Injective fun e ↦ (D.site e).y) :
    D.UniformMixed k envelope.{u,v} := by
  intro P U _
  apply restriction_le O P sx sy (D.mixedWithin P U) U
  · intro e he z
    obtain ⟨_,hp,hq,hr⟩ := (mem_filter.mp he).2
    fin_cases z <;> first | exact hp | exact hq | exact hr
  · intro e he; exact (mem_filter.mp he).2.1

/-- The same frame and field functions as `MinorExtract.rectangles`. -/
theorem of_matched [CharZero F] [Fintype E] (O : Ordinary D) (gen : O.Matched) :
    D.UniformMixed k envelope.{u,v} :=
  of_separated O (site_injective O gen).1 (site_injective O gen).2

/-- No extension of `atMark` from the regular subring to the field, and no
extra assumptions on the valuation at that ordinary reading. -/
theorem of_reading {G : HeightCalibrate.Reading I E F} {T : HeightCalibrate.Slots I E} {S : Finset E}
    (g : G.Good T S) : g.frame.UniformMixed k envelope.{u,v} := by
  let : CharZero F := charZero_of_injective_ringHom (algebraMap k F).injective
  exact of_matched (MinorExtract.of_reading g) (matched_reading g)

end Frame

open Asymptotics Filter in
/-- Single-input, single-envelope endpoint. `f` also has exactly the tail
contract used by `FollowForce.fixed_density`. All induced lists, including
those below a tail threshold, satisfy the *same* bound. -/
theorem uniformMixed (sweep : WindowSweep 2) :
    ∃ f : ℕ → ℝ, Tail f ∧ f =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) ∧
    ∀ {F : Type u} {k : Type v} {I : Type i} {E : Type j} [Field F] [CharZero F] [Field k]
      [CharZero k] [Algebra k F] [Fintype E] (D : Frame I E F) (O : Ordinary D),
      O.Matched → D.UniformMixed k f :=
  ⟨envelope.{u,v},envelope_tail sweep,envelope_littleO sweep,fun _ O g ↦ of_matched O g⟩

open Asymptotics Filter in
/-- Subring-reading endpoint, with no genericity argument to discharge. -/
theorem uniformMixed_reading (sweep : WindowSweep 2) :
    ∃ f : ℕ → ℝ, Tail f ∧ f =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) ∧
    ∀ {F : Type u} {k : Type v} {I : Type i} {E : Type j} [Field F] [Field k] [CharZero k]
      [Algebra k F] {G : HeightCalibrate.Reading I E F} {T : HeightCalibrate.Slots I E}
      {S : Finset E} (g : G.Good T S), g.frame.UniformMixed k f :=
  ⟨envelope.{u,v},envelope_tail sweep,envelope_littleO sweep,fun g ↦ of_reading g⟩

/-- The retained expensive frame uses exactly the same envelope. -/
theorem of_calibrated {F : Type u} {I E : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] {B : ℕ} {T : HeightCalibrate.Slots I E}
    {S : Finset E} {G : HeightCalibrate.Reading I E F} (R : HeightCalibrate.Calibrated B T S G)
    (g : G.Good T S) : (R.frame g).UniformMixed ℂ envelope.{u,0} := of_reading (g.mono R.keep_sub)

end
end MixedJoin
