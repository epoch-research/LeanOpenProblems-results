import Submission.WindowScene12
import Submission.LiftData12

/-! Checked producer of the portable finite-family interface. -/
namespace Erdos101.WindowScene12.Scene
open Exhaust12 AffineSource12 Filter
open scoped Classical
variable {L E F : Type*} [Field F] [DecidableEq L] {A:E→Finset L} {W:DenseWindows A} {S:Sample W} (D:Scene S F)

noncomputable def liftData : LiftData12 (fun l=>hom (D.xy l)) (V S) (H S) where
  level := S.level
  M := S.bound
  growth := S.level_lower
  order n := by simpa only [Fintype.card_coe] using S.order n
  name := fun _=>Subtype.val
  occurs l := (S.grows.eventually (W.exhaust l)).mono (fun _ h=> ⟨⟨_,h⟩,rfl⟩)
  slot := D.x
  distinct n := (D.native n).distinct
  linear n {_ _ _ _} h h1 h2 h3 h4 := (D.native n).linear h h1 h2 h3 h4
  degree n x := by
    convert! (S.minDegree n _ x.2).trans_eq (D.degree_eq n x).symm using 1
    apply congrArg Finset.card; ext e; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  affine l := rfl
  zeroFree n x := fun hz=>by have:=congrFun hz 2; exact one_ne_zero this
  apart n x y h := hom_apart ((D.native n).injective.ne h)
  models := D.models_ex
  secant n e i j h x a b hh := ((D.native n).trace _ h _).2 ((in_hom _ _ _).2 ⟨a,b,hh⟩)
  cap := D.pair_cap

end Erdos101.WindowScene12.Scene
