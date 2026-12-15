import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Submission.F8Geometry
import Submission.GraphCNF

namespace Erdos508

open Erdos508.LRAT

/-- Induced 5-coloring on `Nat` vertices from a 5-coloring of `ℝ²`. -/
noncomputable def inducedColoring (den : Int) (ptsTree : BTree F8Point)
    (cPlane : (SimpleGraph.UnitDistancePlaneGraph Set.univ).Coloring (Fin 5)) (u : Nat) : Fin 5 :=
  match ptsTree.get? (u + 1) with
  | some p => cPlane ⟨p.toR2 den, Set.mem_univ _⟩
  | none => 0

/-- Check that every edge stored in `adj` has Euclidean length 1 in `ptsTree / den`. -/
def checkPairUnitB (den : Int) (ptsTree : BTree F8Point) (u v : Nat) : Bool :=
  match ptsTree.get? (u + 1), ptsTree.get? (v + 1) with
  | some pu, some pv => (pu.sub pv).IsUnit den
  | _, _ => false

def checkAdjUnitB (den : Int) (ptsTree : BTree F8Point) : AdjDB → Bool
  | .leaf => true
  | .node none l r => checkAdjUnitB den ptsTree l && checkAdjUnitB den ptsTree r
  | .node (some (u, nbrs)) l r =>
      nbrs.all (checkPairUnitB den ptsTree u) &&
      checkAdjUnitB den ptsTree l && checkAdjUnitB den ptsTree r

theorem checkPairUnitB_proper {den : Int} (hden : den ≠ 0) {ptsTree : BTree F8Point}
    (cPlane : (SimpleGraph.UnitDistancePlaneGraph Set.univ).Coloring (Fin 5))
    {u v : Nat} (hc : checkPairUnitB den ptsTree u v = true) :
    inducedColoring den ptsTree cPlane u ≠ inducedColoring den ptsTree cPlane v := by
  unfold checkPairUnitB at hc
  unfold inducedColoring
  cases hpu : ptsTree.get? (u + 1) with
  | none => simp [hpu] at hc
  | some pu =>
      cases hpv : ptsTree.get? (v + 1) with
      | none => simp [hpu, hpv] at hc
      | some pv =>
          simp only [hpu, hpv] at hc ⊢
          exact cPlane.valid (F8Point.adj_univ_of_isUnit hden hc)

theorem adjTreeProper_of_planeColoring {den : Int} (hden : den ≠ 0)
    {ptsTree : BTree F8Point} {adj : AdjDB}
    (hunit : checkAdjUnitB den ptsTree adj = true)
    (cPlane : (SimpleGraph.UnitDistancePlaneGraph Set.univ).Coloring (Fin 5)) :
    AdjTreeProper (inducedColoring den ptsTree cPlane) adj := by
  induction adj with
  | leaf => trivial
  | node val l r ihl ihr =>
      cases val with
      | none =>
          simp only [checkAdjUnitB, Bool.and_eq_true] at hunit
          exact ⟨ihl hunit.1, ihr hunit.2⟩
      | some pair =>
          rcases pair with ⟨u, nbrs⟩
          simp only [checkAdjUnitB, Bool.and_eq_true, List.all_eq_true] at hunit
          refine ⟨?_, ihl hunit.1.2, ihr hunit.2⟩
          intro v hv
          exact checkPairUnitB_proper hden cPlane (hunit.1.1 v hv)

/-- Bridge from `¬ Colorable 5` to `χ(ℝ²) ≠ 5`. -/
theorem chromaticNumber_ne_five_of_not_colorable
    (hnc : ¬ (SimpleGraph.UnitDistancePlaneGraph Set.univ).Colorable 5) :
    SimpleGraph.chromaticNumber (SimpleGraph.UnitDistancePlaneGraph Set.univ) ≠ 5 := by
  intro heq
  have hle : SimpleGraph.chromaticNumber (SimpleGraph.UnitDistancePlaneGraph Set.univ) ≤ 5 := by
    rw [heq]
  exact hnc (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)

end Erdos508
