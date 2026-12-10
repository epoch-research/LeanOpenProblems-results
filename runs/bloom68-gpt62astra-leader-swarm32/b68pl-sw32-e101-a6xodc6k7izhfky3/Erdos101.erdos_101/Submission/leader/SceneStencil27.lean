import Submission.SceneField27
import Submission.Stencil8

/-! Named coordinates on the entire uniformly selected component extension. The tags
and fibre relabeling identities hold on *every* scene; one only invokes the geometric
claims about rows/paths/finite redrawings on the full-measure set furnished by the law. -/
namespace Erdos101.SceneStencil27
open Set MeasureTheory StationaryLimit27 PrimaryMarks27 ComponentApply27 SceneField27 Stencil8 Relation
noncomputable section
variable {A K : Type*} [MeasurableSpace A] [Countable K]
variable (ax : Fin 4 → Fin 2 → K)

/-- The actual variable in the masked field diagram is the joint rank and the slot
register. There is no quotient, samplewise choice of name, or rank displacement here. -/
def C : Coordinates (fieldFamily (A:=A) (K:=K)) Rank where
  name g i j := (g, ax i j)
  marked g := {s | s.2 g = true}
  mm := selected_meas

@[simp] theorem mem_marked (s : Scene A K) (g : Rank) : s ∈ (C ax).marked g ↔ s.2 g = true := Iff.rfl

abbrev coord (s : Scene A K) (g : Rank) (i : Fin 4) (c : Fin 2) : E s :=
  ((fieldFamily (A:=A) (K:=K)).D s).x ((C (A:=A) ax).name g i c)

lemma reads (s : Scene A K) (g : Rank) (hg : s ∈ (C ax).marked g) (i : Fin 4) :
    Prod.map (into s) (into s) (coord ax s g i 0,coord ax s g i 1) = RowReach27.point ax s.1 g i :=
  xy_into ax s g hg i

lemma he (g : Rank) (s : Scene A K) :
    ((fieldFamily (A:=A) (K:=K)).D (rolled g s)).Preserves (fieldFamily.D s) (RankField27.translate g) :=
  MaskedField27.preserves (RankField27.translate g) (RankField27.preserves g s.1) (fun _ => Iff.rfl)

lemma hn (g z : Rank) (i : Fin 4) (c : Fin 2) :
    RankField27.translate g ((C (A:=A) ax).name z i c) = (C (A:=A) ax).name (g+z) i c := rfl

lemma hm (g z : Rank) : (C (A:=A) ax).marked (g+z) = rolled g ⁻¹' (C ax).marked z := rfl

lemma hx (g : Rank) (s : Scene A K) (z : Rank) (i : Fin 4) (c : Fin 2) :
    ix s g (coord ax (rolled g s) z i c) = coord ax s (g+z) i c := ix_named s g _

theorem covariance (k : Word Rank) (z : Rank) :
    (C (A:=A) ax).system.bad k z = rolled z ⁻¹' (C ax).system.bad k 0 :=
  (C ax).covariance rolled RankField27.translate he (hn ax) (hm ax) k z

/-- Equality of the whole `Fin 2`-tuple used in a stencil is precisely the original
physical row equality, recognized by *both* named coordinates. -/
lemma point_eq (s : Scene A K) {x y : Rank} (hx : s.2 x=true) (hy : s.2 y=true) (i j : Fin 4) :
    coord ax s x i = coord ax s y j ↔ RowReach27.point ax s.1 x i = RowReach27.point ax s.1 y j := by
  rw [← xy_eq ax s hx hy i j]
  constructor
  · intro h; exact Prod.ext (congrFun h 0) (congrFun h 1)
  · intro h; funext k; fin_cases k
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- Useful input to the atlas's `trails_of_component`. Use `old := (s.2 ·=true)`:
the geometric path between two selected sites ONLY uses selected intermediate sites.
This avoids comparing masked coordinate values at unselected old sites. -/
lemma component {Q : Set (Space A K)} {s : Scene A K} (geom : Geometry ax Q s) {x : Rank} (hx : s.2 x=true) (y : Rank) :
    s ∈ (C ax).marked y ↔ s.2 y=true ∧
      ReflTransGen (fun a b => s.2 a=true ∧ s.2 b=true ∧ ∃ i,coord ax s a i = coord ax s b i) x y := by
  refine ⟨fun hy => ⟨hy,?_⟩,And.left⟩
  have path := geom.path x hx y hy
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨ha,hb,i,eq⟩ := e
    exact (ih ha).tail ⟨ha,hb,i,(point_eq ax s ha hb i i).2 eq⟩

section Geometry
variable {D T : Type*} [MeasurableSpace D]
variable {s : Scene (RankLaw27.Meta D T) K}
local instance ord : LinearOrder (E s) := ordered s
local instance strict : IsStrictOrderedRing (E s) := MaskedField27.row_ordered Prod.fst mask s

include ax in
lemma ordered_of_drawn (hp : FieldGeo27.Admits ax s.1) (hot : ∀z,s.2 z=true → RankLaw27.tagHot s.1 z=1)
    (x y : {z // s ∈ (C ax).marked z}) {i j : Fin 4} (h : i<j) :
    coord ax s x.val i 0 < coord ax s y.val j 0 :=
  (drawn ax hp hot).ordered x y h

end Geometry
end
end Erdos101.SceneStencil27
#print axioms Erdos101.SceneStencil27.covariance
#print axioms Erdos101.SceneStencil27.reads
#print axioms Erdos101.SceneStencil27.component
#print axioms Erdos101.SceneStencil27.ordered_of_drawn
