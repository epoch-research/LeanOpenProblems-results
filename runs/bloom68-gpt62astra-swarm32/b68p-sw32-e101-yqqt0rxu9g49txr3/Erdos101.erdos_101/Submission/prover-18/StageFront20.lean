import Submission.StageFork1
import Submission.ClockStage11
import Submission.FrontWitness26
import Submission.Scratch.GatedStage20

/-! # Numerical failure produces an actual successful four-lane scene -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace E101StageFront20
open Erdos101 E101StageFork1 E101DiamondWindow1 E101LaneField1
open Erdos101.ClockStage11 (R radius_pos radius_large)
open E101RigidityTarget1
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
universe u

private def up : ℤ →+ (ℝ × ℝ) where
  toFun n := (0,n)
  map_zero' := by simp
  map_add' := by intro i j; simp

/-- The original data, residual, frozen screen, extracted observer law and pair
counts in this scene all come from the same gate sequence. -/
theorem front : Front.{u} := by
  intro X _ _ _ Q _ _ O k F p S cal _ _ _ c hc rates _conn bad
  let := unitPoint
  let : ∀ j, Nonempty (Icc (lo p j) (hi p j)) := fun j => ⟨(enc p j 0 (fun _ : Fin k => 0)).1⟩
  let := tagPoints p k
  let L := CalibratedWeak6.lane20 cal
  let g := (S.frame F).rows
  let regs := GatedStage20.registers S.model.layout g
  have hq (i : ℕ) (j : Fin (k+1)) : Measurable (fun x => regs x i j) := by
    refine Fin.lastCases ?_ (fun s => ?_) j
    · simpa only [regs,GatedStage20.registers,Fin.snoc_last] using S.model.layout.hb i
    · simpa only [regs,GatedStage20.registers,Fin.snoc_castSucc] using
        (measurable_pi_iff.mp (measurable_pi_iff.mp (S.frame F).rows_meas i)) s
  obtain ⟨a,ρ,ha,hρ,hbound,hgain⟩ := ClockStage11.constants S.model.M c hc
  let win := ClockStage11.windows S.model.layout a ρ
  have hstrip : FiniteWindow25.GateStrip (P:=base S) S.model win a ρ := ClockStage11.on_gate S.model a ρ
  have hh : ∀ᵐ x ∂S.law, VerticalWindows11.RateData S.model.layout c x :=
    rates.mono fun _x hx i hi => (hx i hi).2
  obtain ⟨hcount,hsmall,hgeom,hkeep⟩ := ClockStage11.ready S.model up (fun _ => rfl) hh hc ha hρ hgain
  let marks (C : ℕ) : Nonempty (StablePair20.Vel (FiniteWindow25.D (P:=base S) S.model a ρ C)) :=
    velPoint (FiniteWindow25.D_nonneg (P:=base S) S.model ha hρ C)
  let dia := E101DiamondWindow1.aperture p S.model.M (by norm_num : (0:ℝ) < 1)
  let src := StageSource25.stage (P:=base S) (m:=fun j => StageRows20.laneSlope (lo p j) (hi p j) k) L regs win 1 radius_pos ha hρ hbound hstrip hq
  obtain ⟨hnon,hwit⟩ := FrontGate26.failure_inputs (P:=base S) S.model (S.frame F) bad
  obtain ⟨C,δ,φ,μ,_,_,_,_,row,_,pos⟩ := E101WindowSignal1.exists_row_limit_of_failure
    (P:=base S) S.model dia.W src dia.room radius_pos radius_large hcount hsmall hgeom hkeep hnon hwit
  have hf (j : Fin 4) : IsFiniteMeasure (CalibratedWeak6.spectrum S F p j) := S.model.slotSpectrum_finite j _
  refine ⟨{ A := 1, hA := by norm_num, dia := dia, D := FiniteWindow25.D (P:=base S) S.model a ρ C,
            hD := FiniteWindow25.D_nonneg (P:=base S) S.model ha hρ C, cap := (C:ℝ≥0), R := R,
            hR := radius_pos, large := radius_large, src := src.source C δ, φ := φ, μ := μ, row := row,
            finite := hf, cert := ?_, pos := pos }⟩
  exact GatedStage20.certified (P:=base S) (lo:=lo p) (hi:=hi p) (k:=k) L g win 1 radius_pos ha hρ hbound hstrip hq
    hsmall row radius_large (fun z hz => (dia.room z hz).1) dia.frontier_null (CalibratedWeak6.target S F p)
    (CalibratedWeak6.ae_lane20 cal radius_pos radius_large) (beta S F p hf)
    (fun j => CalibratedWeak6.target_spec j cal) (fun x i hi => congrArg Prod.snd (cal.view_exact x i hi))

end E101StageFront20
