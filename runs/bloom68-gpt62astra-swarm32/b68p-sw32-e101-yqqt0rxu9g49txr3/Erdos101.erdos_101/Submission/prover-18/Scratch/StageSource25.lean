import Submission.FiniteWindow25
import Submission.Scratch.GateScreen25

/-! # The finite source in the four-measure screen

The screen's four measures are read from the *same* finite normalized
array whose affine event equations are certified on the utility gate. -/

noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped NNReal
namespace Erdos101.StageSource25
open Ordinary29 (OrdinaryModel Plane)
open E101WindowSignal1 (FiniteSource Windows)
open FiniteWindow25 (Cert GateStrip D D_nonneg selected)
open GateScreen25 (Screen onGate onGate_w onGate_success onGate_fits onGate_reads)
open PairAperture.Ordinary (Lane)

set_option synthInstance.maxSize 4096

variable {Ω J : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : ProbabilityMeasure Ω} {O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω)}
  {A : Fin 4 → Type*} [∀ j, MeasurableSpace (A j)] [∀ j, TopologicalSpace (A j)]
  [∀ j, BorelSpace (A j)] [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)]
  {m : ∀ j, C(A j,ℝ)} (L : ∀ j, Lane O j (m j)) (q : Ω → ℕ → J → ℝ) [Countable J]
  {R : ℕ → ℝ} (V : Windows O.layout R) (B : ℝ) {a ρ : ℝ} (hr : ∀ n, 0 < R n)
  (ha : 0 < a) (hρ : 0 < ρ) (hs : 4*a*(2*|O.M|) ≤ 1) (hstrip : GateStrip O V a ρ)
  (hq : ∀ i j, Measurable (fun x => q x i j))

/-- No abstract finite selection, witness-detection or empirical-readout
callbacks remain as inputs. `B` is the macro clock cutoff, not a rate. -/
def stage : FiniteSource V B (D O a ρ) (fun C => Screen A (D O a ρ C) C) (Cert O q) :=
  FiniteWindow25.source O q V B hr ha hρ hs hstrip hq (fun _ => StageScreen20.success)
    (fun _ => StageScreen20.success_clopen) (fun _ => StageScreen20.blank) (fun _ => Bool.noConfusion)
    (fun C n _ => onGate L V (selected O q V ha hρ hq C n) (hr n) (D_nonneg O ha hρ C))
    (fun _ _ _ y => onGate_w L V _ _ _ y) (fun _ _ _ y => onGate_success L V _ _ _ y)

/-- Native on-gate array, exact roster matching `StageRows20` on success. -/
theorem stage_fits {C n : ℕ} {d : ℝ} (y : V.gate C n d)
    (h : ((stage L q V B hr ha hρ hs hstrip hq).onGate C n d).h y ∈ StageScreen20.success) :
    E101RosterSelect1.Fits (V.keep n) (OrdinaryRows25.row O.layout (V.keep n) q (fun _ => R n))
      (fun _ => R n) y.val (((stage L q V B hr ha hρ hs hstrip hq).onGate C n d).w y) :=
  onGate_fits L V (selected O q V ha hρ hq C n) (hr n) (D_nonneg O ha hρ C) y h

/-- The finite measure read at each successful original event uses all
retained labels of that lane. Repeated payloads have the true multiplicities. -/
theorem stage_reads {C n : ℕ} {d : ℝ} (y : V.gate C n d)
    (h : ((stage L q V B hr ha hρ hs hstrip hq).onGate C n d).h y ∈ StageScreen20.success) (j : Fin 4) :
    StageScreen20.unary j (((stage L q V B hr ha hρ hs hstrip hq).onGate C n d).h y) =
      SitePalm.pointLaw (StageScreen20.kept (O:=O) (R n) y.val (V.keep n y.val) j)
        (PairCross.lineWeight (R n))
        (StageScreen20.payload L (R n) y.val (((stage L q V B hr ha hρ hs hstrip hq).onGate C n d).w y) j) :=
  onGate_reads L V (selected O q V ha hρ hq C n) (hr n) (D_nonneg O ha hρ C) y h j

end Erdos101.StageSource25
