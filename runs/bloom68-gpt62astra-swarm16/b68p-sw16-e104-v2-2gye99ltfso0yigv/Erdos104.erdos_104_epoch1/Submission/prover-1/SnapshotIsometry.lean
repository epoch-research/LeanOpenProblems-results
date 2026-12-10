import Submission.DiagonalCopies

/-! # Two-time square test for a split-plane isometry

The two endpoint fields are separate factors of the independent tensor. A generic
square of the product of the two pair discriminants forces the same split Euclidean
isometry at both endpoints, and in particular identical squared distance in the tensor.
No finite generation bound or rational descent of algebraic one-variable maps is needed. -/

namespace Erdos104.SnapshotIsometry

open DiameterAffine DiameterSpecialize DiagonalCopies SquareTaylor
open scoped TensorProduct
universe w
variable {k E L : Type w} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
variable [CharZero k] [IsAlgClosed k]

/-- The split-plane isometry with or without a coordinate interchange. -/
def Aligned (k : Type*) [Field k] {E L : Type*} [Field E] [Field L] [Algebra k E] [Algebra k L]
    (x y X Y : E) (u v U V : L) : Prop :=
  ∃ A B C : k, A ≠ 0 ∧ X = algebraMap k E A*x + algebraMap k E B ∧
    U = algebraMap k L A*u + algebraMap k L B ∧ Y = algebraMap k E A⁻¹*y + algebraMap k E C ∧
    V = algebraMap k L A⁻¹*v + algebraMap k L C

/-- Classification from the shared-coordinate and diameter tests. -/
theorem aligned_or_swapped_of_branch {x y X Y : E} {u v U V : L}
    (h : AlgebraicIndependent k ![x,y]) (g : AlgebraicIndependent k ![u,v])
    (H : AlgebraicIndependent k ![X,Y]) (G : AlgebraicIndependent k ![U,V])
    (test : ∀ (K : Type w) [Field K] [Algebra k K] (e : E →ₐ[k] K) (l : L →ₐ[k] K),
      disc (splitD (e x) (e y) (l u) (l v)) = 0 → disc (splitD (e X) (e Y) (l U) (l V)) = 0) :
    Aligned k x y X Y u v U V ∨ Aligned k x y Y X u v V U := by
  have dx := diagonal_choice (h.transcendental 0) (g.transcendental 0) H G fun K _ _ e l he =>
    test K e l (disc_splitD_eq_zero_iff.mpr (Or.inl he))
  have dy := diagonal_choice (h.transcendental 1) (g.transcendental 1) H G fun K _ _ e l he =>
    test K e l (disc_splitD_eq_zero_iff.mpr (Or.inr (Or.inl he)))
  have diam (K : Type w) [Field K] [Algebra k K] (e : E →ₐ[k] K) (l : L →ₐ[k] K)
      (he : splitD (e x) (e y) (l u) (l v) = 4) :=
    test K e l (disc_splitD_eq_zero_iff.mpr (Or.inr (Or.inr he)))
  obtain ⟨hx,hu⟩ | ⟨hx,hu⟩ := dx <;> obtain ⟨hy,hv⟩ | ⟨hy,hv⟩ := dy
  · exact False.elim (H.transcendental 0 (isAlgebraic_of_independent_inputs h hx hy))
  · exact Or.inl (affine_from_diameter h g H hx hy hu hv diam)
  · have hh : ![X,Y] ∘ (![1,0] : Fin 2 → Fin 2) = ![Y,X] := by funext i; fin_cases i <;> rfl
    have HH := hh ▸ H.comp (![1,0] : Fin 2 → Fin 2) (by decide : Function.Injective (![1,0] : Fin 2 → Fin 2))
    refine Or.inr (affine_from_diameter h g HH hx hy hu hv fun K _ _ e l he => ?_)
    exact (show splitD (e X) (e Y) (l U) (l V) = splitD (e Y) (e X) (l V) (l U) from mul_comm ..) ▸ diam K e l he
  · exact False.elim (H.transcendental 1 (isAlgebraic_of_independent_inputs h hx hy))

variable {Q : Type*} [Field Q] [Algebra (E ⊗[k] L) Q] [IsFractionRing (E ⊗[k] L) Q]

/-- A generic square in the fraction field of the two endpoint factors suffices. -/
theorem aligned_or_swapped {x y X Y : E} {u v U V : L}
    (h : AlgebraicIndependent k ![x,y]) (g : AlgebraicIndependent k ![u,v])
    (H : AlgebraicIndependent k ![X,Y]) (G : AlgebraicIndependent k ![U,V])
    (hs : IsSquare (algebraMap (E ⊗[k] L) Q (disc (tensorD k x y u v) * disc (tensorD k X Y U V)))) :
    Aligned k x y X Y u v U V ∨ Aligned k x y Y X u v V U :=
  aligned_or_swapped_of_branch h g H G fun _ _ _ e l he => disc_eq_zero_on_old_branch e l g he hs

omit [CharZero k] [IsAlgClosed k] in
/-- An aligned pair has identical distances under any two evaluations, including in
target rings where the endpoint product may have specialized noninjectively. -/
theorem Aligned.eval {x y X Y : E} {u v U V : L} (h : Aligned k x y X Y u v U V)
    {R : Type*} [CommRing R] [Algebra k R] (e : E →ₐ[k] R) (l : L →ₐ[k] R) :
    splitD (e x) (e y) (l u) (l v) = splitD (e X) (e Y) (l U) (l V) := by
  obtain ⟨A,B,C,ha,hx,hu,hy,hv⟩ := h
  have haa : algebraMap k R A * algebraMap k R A⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  simp only [splitD,hx,hu,hy,hv,map_add,map_mul,AlgHom.commutes]
  linear_combination -(e x-l u)*(e y-l v)*haa

/-- Under the square test the two split distances agree in every product evaluation. -/
theorem distance_eq {x y X Y : E} {u v U V : L}
    (h : AlgebraicIndependent k ![x,y]) (g : AlgebraicIndependent k ![u,v])
    (H : AlgebraicIndependent k ![X,Y]) (G : AlgebraicIndependent k ![U,V])
    (hs : IsSquare (algebraMap (E ⊗[k] L) Q (disc (tensorD k x y u v) * disc (tensorD k X Y U V))))
    {R : Type*} [CommRing R] [Algebra k R] (e : E →ₐ[k] R) (l : L →ₐ[k] R) :
    splitD (e x) (e y) (l u) (l v) = splitD (e X) (e Y) (l U) (l V) := by
  rcases aligned_or_swapped h g H G hs with hh | hh
  · exact hh.eval e l
  · exact (hh.eval e l).trans (mul_comm ..)

/-- The end result as equality of elements of the tensor of the original fields. -/
theorem tensor_distance_eq {x y X Y : E} {u v U V : L}
    (h : AlgebraicIndependent k ![x,y]) (g : AlgebraicIndependent k ![u,v])
    (H : AlgebraicIndependent k ![X,Y]) (G : AlgebraicIndependent k ![U,V])
    (hs : IsSquare (algebraMap (E ⊗[k] L) Q (disc (tensorD k x y u v) * disc (tensorD k X Y U V)))) :
    tensorD k x y u v = tensorD k X Y U V :=
  distance_eq (R := E ⊗[k] L) h g H G hs (Algebra.TensorProduct.includeLeft (S := k)) (Algebra.TensorProduct.includeRight (R := k))

end Erdos104.SnapshotIsometry
