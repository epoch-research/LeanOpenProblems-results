import Submission.RigidityTarget1
import Submission.DiamondWindow1
import Submission.OrdinaryMacro1
import Submission.Scratch.StageNative20
import Submission.Scratch.CalibratedLane20Use6

/-! The two cuts of calibrated rigidity, on one actual rooted row law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace E101StageFork1
open Erdos101 E101GlobalBands1 E101LaneField1 E101Calibrated1 E101MacroReroot1
open E101RosterSelect1 (Mark)
open Erdos101.Ordinary29 (OrdinaryModel)
open E101DiamondWindow1 (lo hi Aperture)
open E101RigidityTarget1
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000

universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Plane X]
  {Q : Measure X} [IsProbabilityMeasure Q] {O : OrdinaryModel (AddMonoidHom.id Plane) Q}
  {k : ℕ} {F : BoundedFrame3.Frame O.layout Q k} {p : Palette} {S : Domain O}

abbrev base (S : Domain O) : ProbabilityMeasure S.Space := ⟨S.law, inferInstance⟩
abbrev H (p : Palette) (k : ℕ) (D : ℝ) (cap : ℝ≥0) := StageScreen20.H (Tag p k) (StablePair20.Vel D) cap
abbrev Root (S : Domain O) (W : Window) (p : Palette) (k : ℕ) (D : ℝ) (cap : ℝ≥0) :=
  State W S.Space (H p k D cap) (Mark ℕ D)

variable [TopologicalSpace S.Space] [PolishSpace S.Space] [BorelSpace S.Space]

/-- The compact probability topology of the capped unaries uses these witnesses even
when their underlying tag or velocity intervals have not been registered as inhabited. -/
theorem unitPoint : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0,by norm_num,by norm_num⟩⟩
attribute [local instance] unitPoint

theorem tagPoints (p : Palette) (k : ℕ) : ∀ j : Fin 4, Nonempty (Tag p k j) :=
  fun j => ⟨enc p j 0 (fun _ : Fin k => 0)⟩

theorem velPoint {D : ℝ} (hD : 0 ≤ D) : Nonempty (StablePair20.Vel D) :=
  ⟨E101RosterSelect1.zeroMark ℕ hD 0⟩

/-- This is the original `IsRowLimit`, not a copy of any of its assertions. -/
abbrev Row {W : Window} {D : ℝ} (hD : 0 ≤ D) {cap : ℝ≥0}
    (src : ℕ → Source S.Space (H p k D cap) (Mark ℕ D)) (R : ℕ → ℝ) (φ : ℕ → ℕ)
    (μ : ProbabilityMeasure (Root S W p k D cap)) : Prop := by
  letI := tagPoints p k
  letI := velPoint hD
  exact E101OrdinaryMacro1.IsRowLimit (P := base S) S.model W src R φ μ

/-- These are the ordinary slot intensities, with their original (not probability) normalization. -/
abbrev beta (S : Domain O) (F : BoundedFrame3.Frame O.layout Q k) (p : Palette)
    (hf : ∀ j, IsFiniteMeasure (CalibratedWeak6.spectrum S F p j)) (j : Fin 4) : FiniteMeasure (Tag p k j) :=
  ⟨_, hf j⟩

/-- No lane, unary target, score, or spectator law is chosen by this predicate. -/
abbrev Certified (cal : Controller F p S) {W : Window} {D : ℝ} (hD : 0 ≤ D) {cap : ℝ≥0}
    (μ : ProbabilityMeasure (Root S W p k D cap))
    (hf : ∀ j, IsFiniteMeasure (CalibratedWeak6.spectrum S F p j)) : Prop := by
  letI := tagPoints p k
  letI := velPoint hD
  exact StageResult20.Certified (P := base S) (O := S.model) (A := Tag p k)
    (m := fun j => StageRows20.laneSlope (lo p j) (hi p j) k) (L := CalibratedWeak6.lane20 cal)
    (W := W) (D := D) (c := cap) μ (beta S F p hf)
    (FrozenIdent.scoreNorm (StageRows20.velU (lo p) (hi p) k D) (StageRows20.velV (lo p) (hi p) k D))
    (FrozenIdent.scoreDot (StageRows20.velU (lo p) (hi p) k D) (StageRows20.velV (lo p) (hi p) k D)
      (StageRows20.modelU (lo p) (hi p) k D) (StageRows20.modelV (lo p) (hi p) k D))

/-- `src` and `R` are indexed BEFORE the strict extraction in `row`; the latter
fixes all base, observer, mark and spectator marginals of the SAME joint `μ`. -/
structure Scene (cal : Controller F p S) where
  A : ℝ
  hA : 0 < A
  dia : Aperture p S.model.M A
  D : ℝ
  hD : 0 ≤ D
  cap : ℝ≥0
  R : ℕ → ℝ
  hR : ∀ n, 0 < R n
  large : Tendsto R atTop atTop
  src : ℕ → Source S.Space (H p k D cap) (Mark ℕ D)
  φ : ℕ → ℕ
  μ : ProbabilityMeasure (Root S dia.W p k D cap)
  row : Row (S := S) (p := p) (k := k) (W := dia.W) (cap := cap) hD src R φ μ
  finite : ∀ j, IsFiniteMeasure (CalibratedWeak6.spectrum S F p j)
  cert : Certified cal (W := dia.W) hD μ finite
  pos : 0 < (μ.map (measurable_fst.comp measurable_snd).aemeasurable).toMeasure.real {h | h.1 = true}

/-- A common telescope, with *one* compatible topology on the calibrated subtype. -/
abbrev Side (front : Bool) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Plane X]
    {Q : Measure X} [IsProbabilityMeasure Q] [ErgodicVAdd Plane X Q]
    (O : OrdinaryModel (AddMonoidHom.id Plane) Q) {k : ℕ} (F : BoundedFrame3.Frame O.layout Q k)
    {p : Palette} (S : Domain O) (cal : Controller F p S)
    [TopologicalSpace S.Space] [PolishSpace S.Space] [BorelSpace S.Space] {c : ℝ}, 0 < c →
    (∀ᵐ x ∂S.law, healthy S.model.layout x c) → (∀ᵐ x ∂S.law, connected (S.model.layout.sample x)) →
    if front then (¬ AENumerical S.model → Nonempty (Scene cal)) else (Scene cal → False)

abbrev Front := Side.{u} true
abbrev Back := Side.{u} false

/-- Consumes the two independent theorems. In particular the back is NOT invoked
on a new subsequence, a separately constructed screen, or a re-chosen topology. -/
theorem calibrated (make : Front.{u}) (reject : Back.{u}) : CalibratedClaim.{u} := by
  intro X _ _ _ Q _ _ O k F p S cal c hc hr hd
  let := upgradeStandardBorel S.Space
  by_contra bad
  obtain ⟨s⟩ := make O F S cal hc hr hd bad
  exact reject O F S cal hc hr hd s

end E101StageFork1
