import Submission.StaticSeedInput
import Submission.PairedSeeds

/-!
# One pair of unary seed fields at a joint actual mark

The array-level two-role field theorem is applied to actual witness circles
from the retained labels. Both joint extensions lie above the *same literal*
seed field, and every static mark is represented in it without making any
rowwise choices of square roots.
-/
noncomputable section
open Filter Function
namespace Erdos104.StaticSeedInput
open SplitGerms PairedSeeds
open scoped Erdos104.StaticFront Erdos104.SplitGerms

def starOver : UnaryFlip.StarOver kC LC := ⟨base,bar,kPlane.involutive,LPlane.involutive,bar_ground⟩

namespace Sample
variable {P : StaticFront.Sequence} (S : Sample P)

abbrev bs : Fin 7 → ℕ → LC×LC := fun j n => S.seedB n j
abbrev cs : Fin 7 → ℕ → LC×LC := fun j n => S.seedC n j

def rowsB : Rows S.V S.πB Sigma.fst S.cs starOver where
  p := S.B
  a j i := S.AB i j
  q j i := S.QB i j
  shape := .of_forall fun i => shapeB i
  real := .of_forall fun i => realB i

def rowsC : Rows S.V S.πC Sigma.fst S.bs starOver where
  p := S.C
  a j i := S.AC i j
  q j i := S.QC i j
  shape := .of_forall fun i => shapeC i
  real := .of_forall fun i => realC i

abbrev seeds {J : Type*} (V : Ultrafilter J) (n : J→ℕ) :=
  Sfield V (algebraMap kC LC) (atRows n S.bs) (atRows n S.cs)

abbrev jointBase := S.seeds S.V Sigma.fst
abbrev leftBase := S.seeds S.VB Sigma.fst
abbrev rightBase := S.seeds S.VC Sigma.fst

/-- Both moving sites have true coordinate field of degree at most two at
the same joint mark, with explicit off-diagonal conjugates in their *unary*
fields. -/
theorem legs :
    Leg S.V S.πB bar S.leftBase S.jointBase S.B ∧ Leg S.V S.πC bar S.rightBase S.jointBase S.C :=
  paired S.V S.πB S.πC Sigma.fst Sigma.fst Sigma.fst rfl rfl starOver S.bs S.cs S.rowsB S.rowsC
    (.of_forall fun m j => ⟨S.realSeedB m.1 j,S.realSeedC m.1 j⟩)

/-- The actual observed static point, lying in the shared joint seed field. -/
def static : S.jointBase × S.jointBase := staticPt S.V (algebraMap kC LC)
  (atRows Sigma.fst S.bs) (atRows Sigma.fst S.cs) S.A

theorem static_val : SevenDegree.onPt (algebraMap S.jointBase (G S.V LC)) S.static =
    GermSeeds.pt S.V (fun m=>inc (S.A m)) := rfl
end Sample
end Erdos104.StaticSeedInput
