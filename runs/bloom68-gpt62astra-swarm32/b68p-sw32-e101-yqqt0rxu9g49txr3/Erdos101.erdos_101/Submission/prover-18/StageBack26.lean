import Submission.StageFork1
import Submission.CalibratedCoeff2
import Submission.PhysicalSide16
import Submission.Scratch.CheapHMean12
import Submission.ScreenPhysical26

/-! # A calibrated rooted scene cannot have a positive successful spectator

The coefficient and its law come from the very row that certified the native
four screens. No other choice of a row, spectrum, crossing, or frame is made.
-/
noncomputable section
open MeasureTheory Set
namespace E101StageBack26
open Erdos101 E101StageFork1 E101LaneField1
open E101DiamondWindow1 (lo hi)
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
universe u

/-- The back of the fork on the original restricted ordinary process. -/
theorem back : Back.{u} := by
  intro X _ _ _ Q _ _ O k F p S cal _ _ _ c _hc _hr hd sc
  let := unitPoint
  let := tagPoints p k
  let := velPoint sc.hD
  let β := E101StageFork1.beta S F p sc.finite
  obtain ⟨side, nz, sl, sr⟩ := FW16.FramePhysical.physical_side cal hd
  let : ∀ j : Fin 4, NeZero (β j).toMeasure := nz
  let : IsFiniteMeasure (CalibratedLaw6.quartet S F) := CalibratedLaw6.quartet_finite S F
  let ξ : E101StageFork1.Root S sc.dia.W p k sc.D sc.cap → Fin k → ℝ :=
    Cam2.MacroCoeff.rowCoeff (P := base S) S.model (S.frame F)
  obtain ⟨hξ, hj, G⟩ := CalibratedCoeff2.input cal sc.row
    (ScreenEnd26.okSet (k := k) (lo := lo p) (hi := hi p) (D := sc.D) (cap := sc.cap))
    ScreenEnd26.measurableSet_okSet
  exact ScreenPhysical26.false_of_raw (P₀ := base S) (O := S.model) (lo := lo p) (hi := hi p)
    (D := sc.D) (cap := sc.cap) (dom := sc.dia.W.domain) (M := sc.dia.M)
    (CalibratedWeak6.lane20 cal) sc.dia.W.decode sc.μ (S.frame F).rows ξ sc.dia.W.siteLaw β
    ⟨sc.cert.tests, sc.cert.pairs, sc.cert.passive⟩ sc.dia.W.continuous_decode.measurable hξ
    (CalibratedCoeff2.tag_rows cal) (G.fit.mono fun _ hz => hz.1) hj sc.dia.domain sc.dia.W.finite_volume
    (E101DiamondWindow1.unnormalize sc.dia.W) sc.dia.nonneg sc.dia.band
    (fun _ _ h => E101DiamondWindow1.Aperture.gap (p := p) h) (G.fit.mono fun _ hz => hz.2)
    (fun i j => CalibratedWeak6.lane20_hmean_cheap cal (show i.castAdd 2 ≠ j.natAdd 2 by decide +revert))
    sl sr side.frame side.affine side.slot side.cover side.inj sc.pos

end E101StageBack26
