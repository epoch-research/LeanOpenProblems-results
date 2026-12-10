import Submission.CollisionRelation104
import Submission.CollisionFactors104

/-!
# From dense true collisions to the finite factor interface

No new choice of hits, coefficients, factors, or degree bound is made here. The box map
can be chosen after the relation and separately at every index.
-/

namespace Erdos104.CollisionRelation.DenseSections

open Filter

variable {I W A B : Type*} [Field A] {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset W}
    {p q : I × W → Plane A} (S : DenseSections U N w p q)

/-- Input to factor selection with exactly the retained witnesses and actual sections of
`S.Rn i`. It is defined for *every* index, not only those satisfying the density bound. -/
noncomputable def factorInput (i : I) (box : Plane A → B) : CollisionFactors.Input W A B S.D where
  hits := S.hits i
  query a := q (i,a)
  point a := p (i,a)
  box := box
  left := left (S.Rn i)
  right := right (S.Rn i)
  left_ne_zero _ h := (S.good_of_mem h).left_ne_zero
  left_degree_le _ _ := S.left_degree_le i _
  right_ne_zero _ h := (S.good_of_mem h).right_ne_zero
  right_degree_le _ _ := S.right_degree_le i _
  cross_eval _ _ _ _ := S.cross_eval i _ _
  hit_zero _ h := S.hit_zero h

/-- Thus the original density multiplier works without any new loss at this interface. -/
theorem large_factorInput (box : I → Plane A → B) :
    ∀ᶠ i in U, N i ≤ S.multiplier * (S.factorInput i (box i)).hits.card := S.large

end Erdos104.CollisionRelation.DenseSections
