import Submission.EulerScale
import Submission.JetDefs
import Submission.SlopeCertificate

/-! # Transport from the coefficient field to the field used by the packet lift

Take `p := exception P`, `L := p.SplittingField`, and `i := algebraMap K L`.
No absolute irreducibility is needed: prove `p ≠ 0` over `K`, then transport
`exception`, both degrees, and the three identities required by `marked_affine`.
-/
noncomputable section
open Polynomial Erdos104.SlopeCertificate Erdos104.JetInterpolation
open scoped Polynomial.Bivariate
namespace Erdos104.PacketScalarExtension
variable {K L : Type*} [Field K] [Field L] (i : K →+* L)

abbrev bmap (P : K[X][Y]) : L[X][Y] := P.map (mapRingHom i)

lemma dx_bmap (P : K[X][Y]) : dx (bmap i P) = bmap i (dx P) := by
  ext n : 1
  simp only [bmap, coeff_dx, coeff_map, coe_mapRingHom, derivative_map]

lemma natDegree_bmap (P : K[X][Y]) : (bmap i P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (map_injective i i.injective) P

lemma swap_bmap (P : K[X][Y]) : Bivariate.swap (bmap i P) = bmap i (Bivariate.swap P) := by
  ext n j
  simp only [EulerScale.swap_coeff_coeff, bmap, coeff_map, coe_mapRingHom]

lemma wdeg_bmap (P : K[X][Y]) : wdeg (bmap i P) = wdeg P := by
  rw [wdeg, swap_bmap, natDegree_bmap]; rfl

lemma exception_bmap (P : K[X][Y]) : exception (bmap i P) = (exception P).map i := by
  have hi : Function.Injective (mapRingHom i) := map_injective i i.injective
  unfold exception
  rw [show (bmap i P).derivative = bmap i P.derivative from derivative_map .., dx_bmap]
  simp only [bmap, natDegree_map_eq_of_injective hi, resultant_map_map,
    leadingCoeff_map_of_injective hi, coe_mapRingHom, Polynomial.map_mul]

lemma splitting_exception (P : K[X][Y]) :
    (exception (bmap (algebraMap K (exception P).SplittingField) P)).Splits := by
  rw [exception_bmap]; exact SplittingField.splits _

lemma map_mark (P : K[X][Y]) {x y z : K} (h : P.evalEval x y = 0 ∧
    P.derivative.evalEval x y ≠ 0 ∧ (dx P).evalEval x y + P.derivative.evalEval x y * z = 0) :
    (bmap i P).evalEval (i x) (i y) = 0 ∧ (bmap i P).derivative.evalEval (i x) (i y) ≠ 0 ∧
    (dx (bmap i P)).evalEval (i x) (i y) + (bmap i P).derivative.evalEval (i x) (i y) * i z = 0 := by
  simp only [dx_bmap, bmap, derivative_map, map_mapRingHom_evalEval]
  exact ⟨by rw [h.1, map_zero], by simpa using i.injective.ne h.2.1,
    by simpa only [map_add, map_mul, map_zero] using congrArg i h.2.2⟩

/-- Exactly f330's value, nonvanishing partial and slope relation after vertical
rescaling and passage to the splitting field. `y := D x` for a field-side mark. -/
lemma euler_mark (Q : K[X][Y]) {lam : K} (hl : lam ≠ 0) (x y : K) (hs : Simple Q x y) :
    let P := bmap i (EulerScale.eqn Q lam)
    P.evalEval (i x) (i (lam*y)) = 0 ∧ P.derivative.evalEval (i x) (i (lam*y)) ≠ 0 ∧
      (dx P).evalEval (i x) (i (lam*y)) + P.derivative.evalEval (i x) (i (lam*y)) *
        i (JetInterpolation.slope Q lam x y) = 0 := by
  apply map_mark
  simpa only [Erdos104.SlopeCertificate.eval_dx, dxEval, JetInterpolation.slope] using
    EulerScale.mark Q hl x y hs.1 hs.2

end Erdos104.PacketScalarExtension
