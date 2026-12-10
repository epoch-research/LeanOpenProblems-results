import Submission.SceneStencil27
import Submission.AtlasSpatial8

/-! The literal stencil moves and all-row connectedness for the selected-law coordinates.
The stronger saturation statement concerns the *original*, not the clipped, coordinates. -/
namespace Erdos101.SceneAtlas27
open MeasureTheory Set PrimaryMarks27 StationaryLimit27 ComponentApply27 SceneField27 SceneStencil27
noncomputable section
variable {A K : Type*} [MeasurableSpace A] [Countable K]
variable (ax : Fin 4 → Fin 2 → K)

/-- The same fibre isomorphism for all slots, including idle ones. -/
def moves : ActiveChart8.Moves (C (A:=A) ax) rolled where
  move g s := ix s g
  le g s := ix_ordered s g
  hx g s r c := hx ax g s r.1 r.2 c
  hm := hm ax

/-- `Selected` sometimes arrives existentially rather than tagged as `law ...`.
Its measure-preserving maps already give the full action required by the atlas. -/
def action {Q : Set (Space A K)} {P : Measure (Space A K)} {ν : Measure (Scene A K)}
    (h : Selected ax Q P ν) : SquareErgodic15.ZAction ν where
  run := rolled
  zero_run := by
    funext s; apply Prod.ext <;> funext t
    · change s.1 ((0:Rank)+t) = s.1 t; rw [zero_add]
    · change s.2 ((0:Rank)+t) = s.2 t; rw [zero_add]
  add_run p q s := by
    apply Prod.ext <;> funext t
    · change s.1 ((p+q)+t) = s.1 (p+(q+t)); rw [add_assoc]
    · change s.2 ((p+q)+t) = s.2 (p+(q+t)); rw [add_assoc]
  preserves := h.stationary

section Fiber
variable {O D K : Type*} [MeasurableSpace O] [Countable K]
variable (ax : Fin 4 → Fin 2 → K)
variable {s : Scene (RankLaw27.Meta O D) K} {Q : Set (RankLaw27.World O D K)}

omit [MeasurableSpace O] [Countable K] in
/-- A retained row of role `i` cannot equal a row of another role, even at a
*different* hot site, as the order in the finite real drawing separates roles. -/
theorem role_eq (hp : FieldGeo27.Admits ax s.1) {x y : Rank}
    (hx : RankLaw27.tagHot s.1 x=1) (hy : RankLaw27.tagHot s.1 y=1) {i j : Fin 4}
    (same : RowReach27.point ax s.1 x i = RowReach27.point ax s.1 y j) : i=j := by
  let _ := RankField27.order s.1
  let _ : IsStrictOrderedRing (RankField27.F s.1) := RankField27.field_strict s.1
  let p : {z // RankLaw27.tagHot s.1 z=1} × Fin 4 → _ := fun a => RowReach27.point ax s.1 a.1.val a.2
  have drawn : PrimaryGeo12.FinitelyDrawn p := hp.pattern
  let a : {z // RankLaw27.tagHot s.1 z=1} := ⟨x,hx⟩
  let b : {z // RankLaw27.tagHot s.1 z=1} := ⟨y,hy⟩
  have h : (p (a,i)).1=(p (b,j)).1 := congrArg Prod.fst same
  exact le_antisymm (le_of_not_gt fun lt => (drawn.ordered b a lt).ne h.symm)
    (le_of_not_gt fun lt => (drawn.ordered a b lt).ne h)

omit [MeasurableSpace O] [Countable K] in
/-- Full saturation (original names): both ranks may be in different roles and
the target need not initially be known to be inside the selected component. -/
theorem cross_partner (geom : Geometry ax Q s) (hp : FieldGeo27.Admits ax s.1)
    (hhot : ∀ z, RowReach27.active Q s.1 z → RankLaw27.tagHot s.1 z=1)
    {x y : Rank} (hx : s.2 x=true) (hy : RowReach27.active Q s.1 y) {i j : Fin 4}
    (same : RowReach27.point ax s.1 x i = RowReach27.point ax s.1 y j) : s.2 y=true := by
  have eq := role_eq ax hp (hhot _ (geom.active hx)) (hhot _ hy) same
  subst j; exact geom.keep_partner hx hy same

/-- The atlas helper now applies to the actual `Fin 2` tuple via a path entirely
in selected sites; in particular, no equality at a masked-out register is used. -/
theorem connected (geom : Geometry ax Q s) (hp : FieldGeo27.Admits ax s.1)
    (hhot : ∀z,s.2 z=true → RankLaw27.tagHot s.1 z=1) : ActiveChart8.Moves.Connected (C ax) s := by
  let _ : LinearOrder ((fieldFamily (A:=RankLaw27.Meta O D) (K:=K)).D s).CoordField := ordered s
  apply AtlasSpatial8.trails_of_component (C:=C ax) s (fun z => s.2 z=true) (fun x y => component ax geom x.prop y)
  intro x
  apply StrictMono.injective
  intro i j hij
  exact ordered_of_drawn ax hp hhot x x hij

section Law
variable {P : Measure (RankLaw27.World O D K)} {ν : Measure (Scene (RankLaw27.Meta O D) K)}
variable (h : Selected ax Q P ν)
variable (hp : ∀ᵐ ω ∂P, FieldGeo27.Admits ax ω)
variable (hhot : ∀ᵐ ω ∂P, ∀z, RowReach27.active Q ω z → RankLaw27.tagHot ω z=1)
include h hp hhot

theorem ae_connected : ∀ᵐ s ∂ν, ActiveChart8.Moves.Connected (C ax) s := by
  filter_upwards [h.geometry,h.pull_ae hp,h.pull_ae hhot] with s geom ad hot
  exact connected ax geom ad (fun z hz => hot z (geom.active hz))

end Law
end Fiber
end
end Erdos101.SceneAtlas27
#print axioms Erdos101.SceneAtlas27.moves
#print axioms Erdos101.SceneAtlas27.action
#print axioms Erdos101.SceneAtlas27.cross_partner
#print axioms Erdos101.SceneAtlas27.ae_connected
