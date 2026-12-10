import Submission.Physical8
import Submission.SceneAtlas27

/-! Restrict the full retained plot to the actual selected component.  Saturation
is tested on the old physical points, including slots not yet known to be selected. -/
namespace Erdos101.Selected14
open ComponentApply27 Retained14
noncomputable section
universe vL vE uK
variable {O D : Type*} {K : Type uK} [MeasurableSpace O] [Countable K]
variable (ax : Fin 4 → Fin 2 → K) {Q : Set (RankLaw27.World O D K)}
  {s : Scene (RankLaw27.Meta O D) K}

def region_from_plot {L : Type vL} {E : Type vE}
    (geom : Geometry ax Q s) (ad : FieldGeo27.Admits ax s.1)
    (hot : ∀ z, RowReach27.active Q s.1 z → RankLaw27.tagHot s.1 z = 1)
    (Y : Plot (RowReach27.active Q s.1) (fun a => RowReach27.point ax s.1 a.1.val a.2) L E)
    (onto : Function.Surjective Y.ev) (pair : Seed.PairLinear (fun l e => l ∈ Y.W.rows e))
    (listed : ∀ l z, l ∈ Y.W.rows (Y.ev z) ↔ ∃ i, Y.name (z,i) = l) :
    Physical8.Region.{vL,vE,uK} (SceneStencil27.C ax) s where
  old := RowReach27.active Q s.1
  Phys := RankField27.F s.1 × RankField27.F s.1
  L := L
  E := E
  pt0 a := RowReach27.point ax s.1 a.1.val a.2
  Y := Y
  onto := onto
  pair := pair
  listed := listed
  inc _ hz := geom.active hz
  sat _ b hx he := SceneAtlas27.cross_partner ax geom ad hot hx b.1.prop he
  cmp a b := (SceneField27.xy_eq ax s a.1.prop b.1.prop a.2 b.2).symm
  drawn := SceneField27.drawn ax ad (fun z hz => hot z (geom.active hz))

end
end Erdos101.Selected14
#print axioms Erdos101.Selected14.region_from_plot
