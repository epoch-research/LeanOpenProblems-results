import Submission.InitialRoot
import Submission.CapturedReal
import Submission.PencilFunctionField

/-! # The fixed-field tower from the initial data and the mixed-star estimate -/

open Filter Finset
open scoped Erdos104.Gaussian

noncomputable section
namespace Erdos104.InitialTower
open CapturedReal InitialRoot Pencil

variable {u : Ultrafilter ℕ} (R : Prepared u)

/-- The unmodified labelled drawing (not the geometric rank coordinates). -/
def drawing : Original u (fun i => InitialRoot.chart (R.C i)) :=
  CapturedReal.cartesian (fun i => (R.C i).w) (fun i e _ => support_eq_image (R.C i) e)
    (fun i => (R.C i).inj) (fun i e he j => (CapturedReal.sqDist_comm ..).trans ((R.C i).bars e he j))

theorem mobile : Mobile R.F (drawing R) := by
  apply mobile_of_menu (m := id) R.F (drawing R) R.base_atTop
  apply Eventually.of_forall
  intro i e he j k hjk
  exact (R.C i).avoid e he _ ((R.C i).sites e he j) _ ((R.C i).sites e he k)
    (((R.C i).inj e he).ne hjk) ((R.C i).bars e he j) ((R.C i).bars e he k)

/-- Fix this many actual pin names *before* all ordinates and height subjects. -/
def pinCount : ℕ := 2 * 2304 * 2 * ⌈R.p.L / R.p.κ⌉₊ + 2304

theorem pinCount_room : 2 * 2304 * 2 * ⌈R.p.L / R.p.κ⌉₊ ≤ pinCount R := Nat.le_add_right ..

/-- All actual structures share the same lift field and embeddings. -/
structure Tower where
  exponent : ℕ
  lift : R.F.Lift exponent
  field : IntermediateField ℚ (Germ lift.w.toFilter ℝ)
  fg : field.FG
  seq : RawTower field R.p.κ R.p.L R.p.a R.p.B (pinCount R)
  witness : CapturedReal.Witness R.F (drawing R) lift seq
  pencil : CommonLine field

/-- The only premise beyond the prepared charts is a uniform patchwise field-cut estimate. -/
theorem exists_tower (law : FixedCapture.SparseCharts R.F (drawing R).pos) : Nonempty (Tower R) := by
  obtain ⟨s,T,B,hB,S,⟨W⟩⟩ := CapturedReal.persistent R.F (drawing R) law (mobile R) (pinCount R)
  obtain ⟨p⟩ := commonLine_of_fg B hB
  exact ⟨s,T,B,hB,S,W,p⟩

/-- Local copies of the two remaining types of inputs to this reduction. -/
def Mix : Prop := ∀ R : Prepared (hyperfilter ℕ), FixedCapture.SparseCharts R.F (drawing R).pos

theorem of_not_limit (h : ¬ DenseWitness.Limit) (hM : Mix) :
    ∃ R : Prepared (hyperfilter ℕ), Nonempty (Tower R) := by
  obtain ⟨R⟩ := InitialRoot.of_not_limit h
  exact ⟨R,exists_tower R (hM R)⟩

end Erdos104.InitialTower
