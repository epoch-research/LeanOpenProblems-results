import Submission.SlowTower
import Submission.Pencil9Readings

/-! Receiver tests on prover-11's finite diagram. Both images of an old labeled drawing
are genuine drawings in the same real germ; neither requires an order-preserving map. -/

open Filter Erdos104 Erdos104.CapturedReal Erdos104.StarSupport Erdos104.Pencil Erdos104.Gaussian
open scoped Erdos104.Gaussian
namespace Pencil9Diagram
variable {ι : Type*} (u : Ultrafilter ι)
local notation "U" => Germ (u : Filter ι) ℝ
variable {F : IntermediateField ℚ (Germ (u : Filter ι) ℝ)} (p : CommonLine F) (d : CapturedDiagram F)

noncomputable def mapDrawing (σ : F →+* U) : Drawing U d.sites d.centers (SlowTower.slots u d) where
  site v := (σ v.val.1, σ v.val.2)
  center e := (σ e.val.1, σ e.val.2)
  injSite _ _ h := Subtype.ext (Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h)))
  injCenter _ _ h := Subtype.ext (Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h)))
  diffSlots := (SlowTower.drawing u d).diffSlots
  unit e j := by
    have h := congrArg σ (d.bars e j)
    simpa only [StarSupport.dsq, CapturedReal.sqDist, SlowTower.slots, map_add, map_sub, map_pow, map_one] using h

example (e : d.centers) (j : Fin 3) :
    (mapDrawing u d F.val.toRingHom).site (SlowTower.slots u d e j) = Pencil9Readings.old (d.slot e j) := rfl
example (e : d.centers) (j : Fin 3) :
    (mapDrawing u d (p.view.toRingHom.comp p.realIn)).site (SlowTower.slots u d e j) =
      Pencil9Readings.newPos p (d.slot e j) := rfl
example (e : d.centers) (j l : Fin 3) (hjl : j ≠ l) :
    let a := p.site (d.slot e j); let b := p.site (d.slot e l); let δ := (a.1-b.1)*(a.2-b.2)
    IsSquare (FFEndpoint.delta a b) ∧ p.first δ ≠ p.second δ :=
  ⟨Pencil9Readings.square_delta p _ _ e.val (d.bars e j) (d.bars e l),
    Pencil9Readings.old_ne_new p _ _ (d.mobile e j l hjl)⟩
example {e : d.centers} {H : ℕ} : e ∈ SlowTower.slowEdges u p d H ↔
    ∃ j, FFEndpoint.within p.C H (p.site (d.slot e j)) := SlowTower.mem_slowEdges u p

#check CapturedDiagram
#check CapturedDiagram.slot
#check CapturedDiagram.mobile
#check CapturedDiagram.pair_cap
#check RawTower.diagram
#check RawTower.sites_unbounded
#check SlowTower.drawing
#check SlowTower.first_slow
#print axioms CapturedDiagram.pair_cap
#print axioms SlowTower.first_slow
#print axioms mapDrawing
end Pencil9Diagram
