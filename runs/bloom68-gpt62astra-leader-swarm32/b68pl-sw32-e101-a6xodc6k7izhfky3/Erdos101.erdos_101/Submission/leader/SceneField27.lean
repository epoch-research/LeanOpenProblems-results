import Submission.ComponentApply27
import Submission.SeedMask27

/-! The uniform component extension carries one measurable, ordered family of fields and
named primary coordinates. The inclusion in the parent field preserves **all** coordinates
of **every** selected occurrence simultaneously. In particular mask selection neither adds
rank degeneracies nor loses unmarked secant tests from the true planar model. -/
namespace Erdos101.SceneField27
open Set MeasureTheory MvPolynomial PrimaryMarks27 StationaryLimit27 ComponentApply27 MaskedField27
noncomputable section
variable {A K : Type*}

def mask (s : Scene A K) : Set (Rank × K) := {u | s.2 u.1 = true}
abbrev Base (s : Scene A K) := RankField27.diag s.1
abbrev E (s : Scene A K) := RowField Prod.fst mask s
abbrev named (s : Scene A K) := rc Prod.fst mask s
abbrev ordered (s : Scene A K) := rowOrder Prod.fst mask s
abbrev B (s : Scene A K) := active (Base s) (mask s)

abbrev into (s : Scene A K) : E s →ₐ[ℚ] RankField27.F s.1 := incl (Base s) (mask s)
abbrev equivB (s : Scene A K) : E s ≃ₐ[ℚ] B s := equivActive (Base s) (mask s)

lemma marked_value (s : Scene A K) (g : Rank) (hm : s.2 g = true) (k : K) :
    into s (named s (g,k)) = RankField27.coords s.1 (g,k) :=
  (incl_x (Base s) (mask s) _).trans (keep_in _ (show (g,k) ∈ mask s from hm))

lemma order_preserves (s : Scene A K) (x y : E s) :
    (RankField27.order s.1).le (into s x) (into s y) ↔ (ordered s).le x y :=
  incl_le (Base s) (mask s) (RankField27.sig s.1) x y

lemma fg_of_active (s : Scene A K) (h : Algebra.EssFiniteType ℚ (B s)) :
    Algebra.EssFiniteType ℚ (E s) := by
  let := h
  exact Algebra.EssFiniteType.of_surjective (equivB s).symm.toAlgHom (equivB s).symm.surjective

theorem real_and_fg (s : Scene A K) (h : Algebra.EssFiniteType ℚ (B s)) :
    Algebra.EssFiniteType ℚ (E s) ∧ Nonempty (E s →+* ℝ) :=
  ⟨fg_of_active s h,MaskedField27.real (Base s) (mask s) (fg_of_active s h)⟩

abbrev ix (s : Scene A K) (g : Rank) : E (rolled g s) ≃ₐ[ℚ] E s :=
  rowRelabel Prod.fst mask rolled (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) g s

theorem ix_named (s : Scene A K) (g : Rank) (k : Rank × K) :
    ix s g (named (rolled g s) k) = named s (move g k) :=
  rowRelabel_coord Prod.fst mask rolled (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) g s k

theorem ix_ordered (s : Scene A K) (g : Rank) (x y : E (rolled g s)) :
    (ordered s).le (ix s g x) (ix s g y) ↔ (ordered (rolled g s)).le x y :=
  rowRelabel_le Prod.fst mask rolled (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) g s x y

section Borel
variable [MeasurableSpace A]
lemma selected_meas (g : Rank) : MeasurableSet {s : Scene A K | s.2 g = true} := by
  have mh : Measurable fun s : Scene A K => s.2 g := (measurable_pi_apply g).comp measurable_snd
  exact mh (measurableSet_singleton true)
lemma mask_meas (k : Rank × K) : MeasurableSet {s : Scene A K | k ∈ mask s} := selected_meas k.1

abbrev fieldFamily [Countable K] := rowFamily (A:=A) (K:=K) Prod.fst mask measurable_fst mask_meas

theorem section_named [Countable K] (k : Rank × K) :
    (fieldFamily (A:=A) (K:=K)).Section (named · k) :=
  coordinate_section _ _ measurable_fst mask_meas k
end Borel

variable (ax : Fin 4 → Fin 2 → K)
abbrev xy (s : Scene A K) (g : Rank) (i : Fin 4) := (named s (g,ax i 0), named s (g,ax i 1))

theorem xy_into (s : Scene A K) (g : Rank) (hg : s.2 g = true) (i : Fin 4) :
    Prod.map (into s) (into s) (xy ax s g i) = RowReach27.point ax s.1 g i :=
  Prod.ext (marked_value s g hg _) (marked_value s g hg _)

theorem xy_eq (s : Scene A K) {g t : Rank} (hg : s.2 g = true) (ht : s.2 t = true) (i j : Fin 4) :
    xy ax s g i = xy ax s t j ↔ RowReach27.point ax s.1 g i = RowReach27.point ax s.1 t j := by
  rw [← xy_into ax s g hg i, ← xy_into ax s t ht j]
  exact (Function.Injective.prodMap (into s).injective (into s).injective).eq_iff.symm

/- The finite real witnesses from the parent drawing may themselves be masked before
reading them. This is stronger than merely comparing tests supported on the kept mask. -/
section Geometry
variable {D T : Type*} {s : Scene (RankLaw27.Meta D T) K}
local instance ord₀ : LinearOrder (RankField27.F s.1) := RankField27.order s.1
local instance strict₀ : IsStrictOrderedRing (RankField27.F s.1) := RankField27.field_strict s.1
local instance ord : LinearOrder (E s) := ordered s
local instance strict : IsStrictOrderedRing (E s) := row_ordered Prod.fst mask s

lemma value_cut (p : PrimaryMarks27.Poly K) :
    into s (aeval (named s) p) = aeval (RankField27.coords s.1) (cut (mask s) p) := by
  rw [show (DivisionRing.toRatAlgebra : Algebra ℚ (E s)) = OreLocalization.instAlgebra from Subsingleton.elim _ _,
    show (DivisionRing.toRatAlgebra : Algebra ℚ (RankField27.F s.1)) = OreLocalization.instAlgebra from Subsingleton.elim _ _]
  exact incl_eval (Base s) (mask s) p

/-- The whole selected scene is finitely honestly drawable with its signed polynomial
bits and named rank locations in the actual finite web. -/
theorem selected_admits (hp : FieldGeo27.Admits ax s.1) (hot : ∀z,s.2 z=true→ RankLaw27.tagHot s.1 z=1) :
    PrimaryGeo12.Admits {z | s.2 z=true} ax (named s) := by
  classical
  intro U P sub
  obtain ⟨c⟩ := hp U (P.image (cut (mask s))) (fun z hz => hot z (sub z hz))
  refine ⟨⟨c.W,c.node,keep (mask s) c.u,?_,?_,?_⟩⟩
  · intro z i
    rw [← c.site z i]
    exact Prod.ext (keep_in _ (show (z.val,ax i 0) ∈ mask s from sub z.val z.prop))
      (keep_in _ (show (z.val,ax i 1) ∈ mask s from sub z.val z.prop))
  · intro p hp'
    have e := c.eqv _ (Finset.mem_image_of_mem _ hp')
    rw [← value_cut] at e
    simpa only [map_eq_zero, eval_cut] using e
  · intro p hp'
    have e := c.neg _ (Finset.mem_image_of_mem _ hp')
    rw [← value_cut] at e
    have hneg (x : E s) : x < 0 ↔ into s x < 0 := by
      rw [lt_iff_not_ge,lt_iff_not_ge,← map_zero (into s), order_preserves]
    rw [hneg]
    simpa only [eval_cut] using e

/-- In particular every finite subdiagram in the intrinsic masked field is a single
honest real drawing. `FinitelyDrawn.cap`, `.trace`, `.ordered`, `.nonfive` and
`.line_injective` now apply without moving into the parent field. -/
theorem drawn (hp : FieldGeo27.Admits ax s.1) (hot : ∀z,s.2 z=true→ RankLaw27.tagHot s.1 z=1) :
    PrimaryGeo12.FinitelyDrawn (fun a : ({z // s.2 z = true} × Fin 4) => xy ax s a.1.val a.2) :=
  PrimaryGeo12.Admits.pattern (selected_admits ax hp hot)

end Geometry
end
end Erdos101.SceneField27

#print axioms Erdos101.SceneField27.fieldFamily
#print axioms Erdos101.SceneField27.ix_ordered
#print axioms Erdos101.SceneField27.marked_value
#print axioms Erdos101.SceneField27.real_and_fg
#print axioms Erdos101.SceneField27.drawn
