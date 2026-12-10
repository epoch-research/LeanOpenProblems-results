import Submission.TangentNode
import Submission.SidonScores

/-! # Handshake between the actual polar normalizer and the balanced-node theorem -/
noncomputable section
namespace Erdos104.ParabolicSidon
open ParabolicScale ParabolicChart ParabolicFiber FixedSpokes Finset
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (P : Family I A B C F) {E : Finset I} {o s γ μ : F}
    (D : Chart v P E o s γ μ)

def scores : ParabolicCells.Scores (Residue v) A B C I where
  M := E; a := P.a; b := P.b; c := P.c
  ξ := D.ξ; u := fun j ↦ uval v true s o μ (P.pb j).1
  v := fun k ↦ uval v false s o μ (P.pc k).1
  h := D.hb; k := D.hc; x := xt v P o μ; y := yt v P s γ μ; r := red v (s-o)
  ne := by
    intro h; have H := (ShearDirections.red_zero_iff v D.sz.unit.le).mp h
    simpa only [D.sz.unit,lt_self_iff_false] using H
  owns := D.owns
  line := fun e he ↦ by simpa only [PolarSecant.score,if_true,yt,xt,Family.bz] using D.line e he
  quad := fun e he ↦ by simpa only [PolarSecant.score,Bool.false_eq_true,if_false,yt,xt,Family.cz] using D.quad e he

lemma tangent_iff (e : I) : (scores v P D).Tangent e ↔ Tangent v P s o μ e := Iff.rfl

lemma cells_eq (e : I) : (scores v P D).cell e = cell v P s o γ μ E e := by
  classical
  ext f; rw [mem_cell]; exact mem_filter

end Erdos104.ParabolicSidon
