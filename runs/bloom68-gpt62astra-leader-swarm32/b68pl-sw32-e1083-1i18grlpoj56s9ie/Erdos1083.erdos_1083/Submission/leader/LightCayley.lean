import Submission.CayleyProjection
import Submission.LightProjection

/-!
# Light parameters for a signed generic Cayley frame

The intrinsic coordinates are ordered `(b,a)`. Their visible coordinates are
`b - M*a`, where `M = MixedFrameField.signedCayley t sgn u` over the frame field `F`.
Only `u` must be independent over `k`; the translation `c` is arbitrary.
-/

namespace Erdos1083.LightCayley
open MvPolynomial NormField
open scoped BigOperators

variable {d : ℕ} {k F Ω : Type} [Field k] [Field F] [Algebra k F] [Field Ω]
  [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [CharZero Ω]

/-- The normalized center test in difference coordinates, for either signed frame. -/
theorem signed_center_test {A : Type} [CommRing A] [Algebra k A]
    (hdim : Algebra.trdeg k A < (d : Cardinal))
    (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent k u)
    (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1)
    (w : Fin d ⊕ Fin d → Ω) (hw : ∃ i, w i = 1)
    (hcenter : ∀ j, w (.inl j) = ∑ i, MixedFrameField.signedCayley t sgn u j i • w (.inr i)) :
    ¬ (Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) + 1 ≤ Algebra.trdeg k A) :=
  CayleyRows.signed_avoid_trdeg hdim u hu t sgn hs w hw fun j ↦
    (CayleyRows.sum_rows _ w j).trans (sub_eq_zero.mpr (hcenter j))

variable [IsAlgClosed Ω]

include Ω in
/-- Evaluation version for a generating tuple in a possibly noncanonical function field `L`.
The algebraically closed field for the center test need not contain `L`. -/
theorem exists_chart_parameters_of_eval {L : Type*} [Field L] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent k u)
    (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (c : Fin d → F)
    (J : Ideal (MvPolynomial (Fin d ⊕ Fin d) k)) [J.IsPrime]
    (hdim : Algebra.trdeg k (MvPolynomial (Fin d ⊕ Fin d) k ⧸ J) < (d : Cardinal))
    (x : Fin d ⊕ Fin d → L) (hx : base F x = ⊤)
    (hker : ∀ f ∈ J, aeval (LightProjection.intrinsic (MixedFrameField.signedCayley t sgn u) c x) f = 0) :
    ∃ r ≤ d, ∃ b : Fin r → Fin d → F,
      LightProjection.Parameters (F := F) x fun j ↦ aeval x (LightProjection.light b j) := by
  let : CharZero F := (algebraMap F Ω).charZero
  exact LightProjection.exists_chart_parameters_of_eval _ c J x hx hker
    (signed_center_test (Ω := Ω) hdim u hu t sgn hs)

include Ω in
/-- If a shifted-chart prime contains the pullback of a constant prime of dimension `< d`,
its function field has scale-respecting parameters consisting solely of light linear forms.
No equality of ideals, independence over the point field, or restriction on `c` is required.
When `F` has characteristic zero one may use `(Ω := AlgebraicClosure F)`. -/
theorem exists_chart_parameters (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent k u)
    (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (c : Fin d → F)
    (J : Ideal (MvPolynomial (Fin d ⊕ Fin d) k)) [J.IsPrime]
    (hdim : Algebra.trdeg k (MvPolynomial (Fin d ⊕ Fin d) k ⧸ J) < (d : Cardinal))
    (P : Ideal (MvPolynomial (Fin d ⊕ Fin d) F)) [P.IsPrime]
    (hJ : (J.map (MvPolynomial.map (algebraMap k F))).map
      (LightProjection.shear (MixedFrameField.signedCayley t sgn u) c) ≤ P) :
    ∃ r ≤ d, ∃ b : Fin r → Fin d → F,
      LightProjection.Parameters (F := F) (fracCoord F P) fun j ↦
        aeval (fracCoord F P) (LightProjection.light b j) := by
  let : CharZero F := (algebraMap F Ω).charZero
  exact LightProjection.exists_chart_parameters _ c J P hJ
    (signed_center_test (Ω := Ω) hdim u hu t sgn hs)

#print axioms signed_center_test
#print axioms exists_chart_parameters_of_eval
#print axioms exists_chart_parameters

end Erdos1083.LightCayley
