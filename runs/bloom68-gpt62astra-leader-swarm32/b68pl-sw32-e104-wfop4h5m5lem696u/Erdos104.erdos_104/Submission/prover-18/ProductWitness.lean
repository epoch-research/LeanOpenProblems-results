import Submission.ProductLaw

/-! # Four-coordinate transfer of the product chord law -/

open scoped TensorProduct
namespace Erdos104.ProductLaw
universe u
variable {k A B : Type u} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]
  [CharZero k] [IsAlgClosed k] [Algebra.EssFiniteType k B] [IsDomain (A ⊗[k] B)]

/-- The `Fin 4` vector of coefficients used for transferring a common bilinear carrier. -/
theorem witness (x y : A) (z w : B) (hx : Transcendental k x) (hy : Transcendental k y)
    (hz : Transcendental k z) (hw : Transcendental k w)
    (hsq : IsSquare (algebraMap _ (FractionRing (A⊗[k]B)) (Disc (k:=k) x y z w))) :
    ∃ r : Fin 4 → k, r ≠ 0 ∧
      algebraMap k A (r 0)*x*y + algebraMap k A (r 1)*x + algebraMap k A (r 2)*y + algebraMap k A (r 3)=0 ∧
      algebraMap k B (r 0)*z*w + algebraMap k B (r 1)*z + algebraMap k B (r 2)*w + algebraMap k B (r 3)=0 := by
  obtain ⟨a,b,c,d,hn,hA,hB⟩ := common hx hy hz hw hsq
  let r : Fin 4 → k := ![a,b,c,d]
  refine ⟨r,?_,hA,hB⟩
  intro hr
  rcases hn with h|h|h|h
  · exact h (congrFun hr 0)
  · exact h (congrFun hr 1)
  · exact h (congrFun hr 2)
  · exact h (congrFun hr 3)

end Erdos104.ProductLaw
