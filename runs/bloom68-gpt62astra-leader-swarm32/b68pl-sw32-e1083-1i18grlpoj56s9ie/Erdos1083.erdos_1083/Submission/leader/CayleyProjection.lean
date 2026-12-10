import Submission.CayleyRows
import Submission.FiniteProjection

/-! # Integrality for a fixed signed Cayley projection

On a constant locus of dimension `< d`, an independent Cayley chart gives a finite
projection. We retain a homogeneous weight `r` for use on a Kummer branch.
-/

open Module MvPolynomial Matrix Algebra Set
open scoped Matrix

noncomputable section
namespace Erdos1083.CayleyRows
variable {d : ℕ} {K F A A' Ω B : Type}
  [Field K] [Field F] [Algebra K F] [CommRing A] [IsDomain A] [Algebra K A]
  [CommRing A'] [Algebra K A'] [Algebra F A'] [IsScalarTower K F A']
  [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
  [CommRing B] [Algebra F B]

include Ω in
/-- Every scaled original coordinate of a small constant locus is integral whenever the scale
and all scaled visible coordinates lie in `S`. Here the visible coordinates are the differences
`b - U*a` for the *same fixed generic signed Cayley matrix* used in the frame chart. -/
theorem scaled_integral_of_signedCayley (hdim : trdeg K A < (d : Cardinal))
    (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent K u)
    (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (x : Fin d ⊕ Fin d → A)
    (φ : A →ₐ[K] A') (ψ : A' →ₐ[F] B) (r : B) (S : Subalgebra F B) (hr : r ∈ S)
    (hrows : ∀ j, r * (ψ (φ (x (.inl j))) - ∑ i,
        MixedFrameField.signedCayley t sgn u j i • ψ (φ (x (.inr i)))) ∈ S)
    (i : Fin d ⊕ Fin d) : IsIntegral S (r * ψ (φ (x i))) := by
  apply ProjectionCone.scaled_integral_of_center_trdeg x (rows (MixedFrameField.signedCayley t sgn u))
    (signed_avoid_trdeg (Ω := Ω) hdim u hu t sgn hs) φ ψ r S hr _ i
  intro j
  simpa only [sum_rows] using hrows j

end Erdos1083.CayleyRows
