import Submission.Proof.MinorExtractCriterion
import Submission.Proof.HeightCalibratePhysical

/-! # Matched readings, including the regular calibration frame
This adapter does not require `AtConstants`. It keeps the exact site subtype
and pin/center functions of the physical reading. -/
namespace MinorExtract
noncomputable section
open Audit104.FollowForce Finset
open scoped Classical ComplexConjugate
variable {I E F L : Type*} [Field F] [Field L] [CharZero L]

theorem Ordinary.matched_twoLevel [CharZero F] {D : Frame I E F} (O : Ordinary D) (mid : Slot I E → L)
    (physical_to_mid : Generic (tuple (split ∘ O.pos) (split ∘ O.key)) mid)
    (mid_to_field : Generic mid (tuple (pairPt ∘ D.pin) (pairPt ∘ D.site))) : O.Matched :=
  physical_to_mid.trans mid_to_field

open HeightCalibrate
variable {G : Reading I E F} {T : Slots I E} {S : Finset E}

/-- Input adapter for `HeightCalibrate.Reading.Good.frame` on any restriction. -/
def of_reading (g : G.Good T S) : Ordinary g.frame where
  pos := G.pos
  key := G.center ∘ Subtype.val
  pins := g.pins
  sites := fun e f h => Subtype.ext (g.sites e.property f.property h)
  p_unit e := g.distance e.property 2
  q_unit e := g.distance e.property 0
  r_unit e := g.distance e.property 1

/-- Regular specialization implies ALL rational nonvanishing tests, without
an extension of the reading to a field map or any `ℂ`-linearity assumption. -/
theorem matched_reading [CharZero F] (g : G.Good T S) : (of_reading g).Matched := by
  let v : Slot I S → G.reg := tuple (fun i => ((G.pinR i).x,(G.pinR i).y)) (fun e => ((G.siteR e).x,(G.siteR e).y))
  have lo : G.atMark ∘ v = tuple (split ∘ (of_reading g).pos) (split ∘ (of_reading g).key) := by
    funext x; rcases x with ⟨i,j⟩; cases i with
    | inl i => fin_cases j; exact rfl; exact G.pin_real i
    | inr e => fin_cases j; exact rfl; exact G.site_real e
  have up : G.reg.subtype ∘ v = tuple (pairPt ∘ g.frame.pin) (pairPt ∘ g.frame.site) := by
    funext x; rcases x with ⟨i,j⟩; cases i <;> fin_cases j <;> rfl
  unfold Ordinary.Matched; rw [← lo,← up]; exact generic_of_regular G.reg G.atMark v

/-- The numerical price may come directly on calibration's `good.ordinary`
(mark order there is `q,r,p`). No comparison between two numerical choices of
witness is needed. The filter is tested at the ordinary site of each label. -/
theorem reading_price (g : G.Good T S) (M : Finset S) {d L : ℕ} (pos : 0 < L) (h : PoorAt d L g.frame.n g.ordinary) :
    WallPrice (Carried G.pos d) g.frame.T.p g.frame.T.q M (g.frame.n^2/L) :=
  wallPrice_of_keys M G.pos (G.center ∘ Subtype.val) _ _ g.ordinary 2 0 (by decide) (of_reading g).sites.injOn
    (fun e _ => ⟨mem_image_of_mem _ e.property,g.wires e.property 2,g.wires e.property 0⟩) pos h

end
end MinorExtract
