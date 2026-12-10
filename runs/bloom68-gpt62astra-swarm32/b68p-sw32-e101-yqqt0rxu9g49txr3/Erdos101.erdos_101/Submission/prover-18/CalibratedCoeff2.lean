import Submission.MacroJoint2
import Submission.Calibrated1

/-! # Gated row fits in the native compact lane coordinates

Both paired sums below use the *same* coefficient on the actual row-limit state.  The
unrestricted base product is retained separately. There are no tests on dummy names.
-/
set_option autoImplicit false

open MeasureTheory Set TopologicalSpace E101MacroReroot1 E101OrdinaryMacro1
open E101RosterSelect1 (Mark)
open E101GlobalBands1 E101Calibrated1 E101LaneField1
open Erdos101.Ordinary29 (OrdinaryModel)
open Erdos101.Cam2.MacroCoeff
namespace Erdos101.CalibratedCoeff2

variable {Ω H : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {O : OrdinaryModel (AddMonoidHom.id Plane) P}
  {k : ℕ} {F : BoundedFrame3.Frame O.layout P k} {p : Palette} {S : Domain O} (C : Controller F p S)

/-- This tag is definitionally `CalibratedWeak6.tag`, hence the `.lab` of its `lane20`. -/
noncomputable abbrev tag (S : Domain O) (F : BoundedFrame3.Frame O.layout P k) (p : Palette) :=
  view S.model.layout p (S.frame F).rows

/-- Strip only the subtype wrappers from the intrinsic coordinates of the native lane. -/
abbrev g {p : Palette} {k : ℕ} {j : Fin 4} (a : Tag p k j) : Fin k → ℝ := fun n => (a.2 n).1

include C

theorem tag_rows (j : Fin 4) (x : S.Space) (i : ℕ) (hi : i ∈ S.model.layout.line x)
    (hj : S.model.layout.slot x i = j) : g (tag S F p j x i) = (S.frame F).rows x i := by
  subst j
  exact congrArg Prod.snd (C.view_exact x i hi)

noncomputable abbrev baseProb (S : Domain O) : ProbabilityMeasure S.Space := ⟨S.law,inferInstance⟩

variable [TopologicalSpace S.Space] [PolishSpace S.Space] [BorelSpace S.Space]
  [MeasurableSpace H] [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H]
  [ErgodicVAdd Plane Ω P]
  {W : Window} {D : ℝ} {A : ℕ → Source S.Space H (Mark ℕ D)} {R : ℕ → ℝ} {φ : ℕ → ℕ}
  {μ : ProbabilityMeasure (State W S.Space H (Mark ℕ D))}

local notation "Z" => State W S.Space H (Mark ℕ D)
local notation "P₀" => baseProb S
local notation "ξ" => (rowCoeff (P := P₀) S.model (S.frame F) : Z → Fin k → ℝ)

/-- A native row law needs no extra assumption of equivariance on the frame reader. -/
theorem nativeLaw (h : IsRowLimit (P := P₀) S.model W A R φ μ) : Law (P := P₀) S.model (S.frame F) μ := by
  have : ErgodicVAdd Plane S.Space (P₀ : Measure S.Space) := S.ergodic
  exact Erdos101.Cam2.MacroCoeff.law (P := P₀) S.model h (S.frame F) (fun t => ae_of_all _ (C.rows_cov t))

/-- At any two true slot IDs, including on a Borel success gate. The predicate `E q`
can in particular be the exact closed-window hit event. It need not be independent of ξ. -/
theorem fitsOnIDs (h : IsRowLimit (P := P₀) S.model W A R φ μ) (T : Set H)
    {j l : Fin 4} {E : ℕ × ℕ → Set S.Space}
    (hit : ∀ q x, x ∈ E q → (q.1 ∈ S.model.layout.line x ∧ S.model.layout.slot x q.1 = j) ∧
      (q.2 ∈ S.model.layout.line x ∧ S.model.layout.slot x q.2 = l)) :
    ∀ q : ℕ × ℕ, ∀ᵐ z ∂success μ T, z.1 ∈ E q →
      (W.decode z.2.2.1).1 * (z.2.2.2 q.1).1.val + (z.2.2.2 q.1).2.val =
        ∑ n, g (tag S F p j z.1 q.1) n * ξ z n ∧
      (W.decode z.2.2.1).1 * (z.2.2.2 q.2).1.val + (z.2.2.2 q.2).2.val =
        ∑ n, g (tag S F p l z.1 q.2) n * ξ z n := by
  intro q
  filter_upwards [ae_restrict_of_ae (nativeLaw C h).fit] with z hz hq
  obtain ⟨⟨hi, hslot⟩, hj, hslot'⟩ := hit q z.1 hq
  rw [tag_rows C _ z.1 _ hi hslot, tag_rows C _ z.1 _ hj hslot']
  exact ⟨hz.1 _ hi, hz.1 _ hj⟩

/-- All ordinary-law data for the ID comparison, including its **unrestricted decoded**
joint premise. The spectator and coefficient may be dependent. -/
theorem input (h : IsRowLimit (P := P₀) S.model W A R φ μ) (T : Set H) (hT : MeasurableSet T) :
    Measurable ξ ∧
    (μ : Measure Z).map (fun z => (z.1, planar W z, ξ z)) =
      S.law.prod ((μ : Measure Z).map fun z => (planar W z,ξ z)) ∧
    GatedLaw (P := P₀) S.model (S.frame F) μ T := by
  have L := nativeLaw C h
  refine ⟨L.measurable, ?_, Law.gated (P := P₀) S.model h (S.frame F) L T hT⟩
  simpa [success] using (Law.gated (P := P₀) S.model h (S.frame F) L univ MeasurableSet.univ).joint

end Erdos101.CalibratedCoeff2
