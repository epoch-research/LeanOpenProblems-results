import Submission.OrdinaryGate25
import Submission.WindowSignal1
import Submission.Scratch.StageScreen20

/-! The selector's Borel flag and its chosen velocity array, on the literal f854
utility gate. The four measures are made by f20 at the original root and scale. -/
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped NNReal
namespace Erdos101.GateScreen25
open Ordinary29 (OrdinaryModel Plane)
open PairAperture.Ordinary (Lane)
open StageScreen20 (atRoot payload kept unary)
open E101RosterSelect1 (Mark Cell)
open E101WindowSignal1 (Windows)
open E101MacroReroot1 (Source)
open OrdinaryGate25 (Selection)

set_option synthInstance.maxSize 4096

abbrev Vel (D : ℝ) := Cell D × Cell D
abbrev Screen (A : Fin 4 → Type*) [∀ j, MeasurableSpace (A j)] (D : ℝ) (C : ℕ) :=
  StageScreen20.H A (Vel D) (C : ℝ≥0)

def bit {X : Type*} (E : Set X) (x : X) : Bool := by classical exact if x ∈ E then true else false

@[simp] theorem bit_eq_true {X : Type*} {E : Set X} {x : X} : bit E x = true ↔ x ∈ E := by
  classical by_cases h : x ∈ E <;> simp [bit,h]

theorem measurable_bit {X : Type*} [MeasurableSpace X] {E : Set X} (hE : MeasurableSet E) :
    Measurable (bit E) := by
  classical exact Measurable.ite hE measurable_const measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : ProbabilityMeasure Ω} {O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω)}
  {A : Fin 4 → Type*} [∀ j, MeasurableSpace (A j)] [∀ j, TopologicalSpace (A j)]
  [∀ j, BorelSpace (A j)] [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)]
  {m : ∀ j, C(A j,ℝ)} (L : ∀ j, Lane O j (m j)) {R : ℕ → ℝ} (V : Windows O.layout R)
  {J : Type*} {q : Ω → ℕ → J → ℝ} {good : Set Ω} {C n : ℕ} {d K : ℝ}
  (s : Selection O.layout (V.keep n) q (fun _ ↦ R n) K good)

/-- The second projection of the utility test is the needed deterministic cap,
not a probabilistic bound or a bound on just one slot. -/
theorem gateCap (y : V.gate C n d) :
    ((O.layout.slab y.val (R n)).card : ℝ) ≤ ((C : ℝ≥0) : ℝ) * R n := by
  simpa only [NNReal.coe_natCast] using y.property.2.1

/-- Native callback for `FiniteSource.onGate`: on success keep all the true
slot IDs (including repeated payloads), use the physical offset divided by R,
and attach `s.z` without any further normalization. `good` is arbitrary;
normally the selector is already gated, or `good = univ`. -/
def onGate (hr : 0 < R n) (hK : 0 ≤ K) : Source (V.gate C n d) (Screen A K C) (Mark ℕ K) := by
  letI : Nonempty (Vel K) := ⟨E101RosterSelect1.zeroMark ℕ hK 0⟩
  let ok (y : V.gate C n d) := bit s.flag y.val
  let hc (y : V.gate C n d) (_ : ok y = true) := gateCap V y
  exact ⟨fun y ↦ atRoot L (R n) y.val (V.keep n y.val) (s.z y.val) (ok y) hr (C : ℝ≥0) (hc y),
    fun y ↦ s.z y.val,
    StageScreen20.measurable_atRoot L measurable_subtype_coe ((V.measurable_keep n).comp measurable_subtype_coe)
      (fun i ↦ ((measurable_pi_apply i).comp s.meas_z).comp measurable_subtype_coe)
      ((measurable_bit s.meas_flag).comp measurable_subtype_coe) hr (C : ℝ≥0) hc,
    s.meas_z.comp measurable_subtype_coe⟩

variable (hr : 0 < R n) (hK : 0 ≤ K) (y : V.gate C n d)

@[simp] theorem onGate_w : (onGate L V s hr hK).w y = s.z y.val := rfl

theorem onGate_success : (onGate L V s hr hK).h y ∈ StageScreen20.success ↔ y.val ∈ s.flag :=
  bit_eq_true

/-- Actual stage evaluation with exactly the callback's `w` and the actual
`Finset.inter` in `StageScreen20.kept`. No test-function or AE approximation. -/
theorem onGate_reads (h : (onGate L V s hr hK).h y ∈ StageScreen20.success) (j : Fin 4) :
    unary j ((onGate L V s hr hK).h y) =
      SitePalm.pointLaw (kept (O:=O) (R n) y.val (V.keep n y.val) j) (PairCross.lineWeight (R n))
        (payload L (R n) y.val ((onGate L V s hr hK).w y) j) :=
  StageScreen20.atRoot_ok L (R n) y.val (V.keep n y.val) (s.z y.val) (bit s.flag y.val)
    hr (C : ℝ≥0) (fun _ ↦ gateCap V y) h j

/-- The hypothesis of `StageRows20.scores_of_fit` is true for the same
empirical array on success (including the actual model rows). -/
theorem onGate_fits (h : (onGate L V s hr hK).h y ∈ StageScreen20.success) :
    E101RosterSelect1.Fits (V.keep n) (OrdinaryRows25.row O.layout (V.keep n) q (fun _ ↦ R n))
      (fun _ ↦ R n) y.val ((onGate L V s hr hK).w y) := by
  refine ⟨s.support y.val, ?_, s.fits y.val⟩
  simpa only [onGate_w, E101RosterSelect1.energy, E101RosterSelect1.dprod, pow_two] using
    s.energy y.val ((onGate_success L V s hr hK y).mp h)

end Erdos101.GateScreen25
