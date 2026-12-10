import Submission.AlgebraicLower.PolynomialIncidence
import Submission.AlgebraicLower.RootedUnionBalance

/-!
# Rooted union incidence: interpolation plus incident-edge balance

For a collision pattern represented by a finite union of rooted copies, this
module proves the actual `P + b*r` transcendence-degree budget. The polynomial
equations are evaluated at the ordered endpoint vectors, and interpolation
supplies all independent constraints. Distinctness is required only of those
ordered edge points; coordinates on opposite host sides may coincide.
-/

noncomputable section

namespace Erdos571Lower

/-- The two endpoint vectors of an oriented edge, in `2*b` coordinates. -/
def orderedEdgePoint {V E L : Type*} (b : ℕ)
    (src dst : E → V) (x : V × Fin b → L) (e : E) : Fin b ⊕ Fin b → L :=
  Sum.elim (fun j ↦ x (src e, j)) (fun j ↦ x (dst e, j))

/-- Separate injectivity on the two host classes is sufficient for distinct
edge points. No inequality is imposed between vectors on opposite sides. -/
theorem orderedEdgePoint_injective {V E L C : Type*} (b : ℕ)
    (src dst : E → V) (hedge : Function.Injective (fun e ↦ (src e, dst e)))
    (color : V → C) (left right : C)
    (hleft : ∀ e, color (src e) = left) (hright : ∀ e, color (dst e) = right)
    (x : V × Fin b → L)
    (hx : ∀ u v, color u = color v →
      (∀ j, x (u, j) = x (v, j)) → u = v) :
    Function.Injective (orderedEdgePoint b src dst x) := by
  intro e f h
  apply hedge
  apply Prod.ext
  · apply hx _ _ ((hleft e).trans (hleft f).symm)
    intro j
    exact congrFun h (Sum.inl j)
  · apply hx _ _ ((hright e).trans (hright f).symm)
    intro j
    exact congrFun h (Sum.inr j)

/-- Incidence budget for a finite oriented graph satisfying the union-balance
inequality. The polynomials and their coefficient coordinates are explicit. -/
theorem trdeg_graph_incidence_le
    {k L V E : Type*} [Field k] [Field L] [Algebra k L] [Fintype V] [Fintype E]
    (a b r D : ℕ) (src dst : E → V) (x : V × Fin b → L)
    (hx : Function.Injective (orderedEdgePoint b src dst x))
    (hD : Fintype.card E - 1 ≤ D)
    (f : Fin a × BoundedMonomial (Fin b ⊕ Fin b) D → L)
    (hf : ∀ c e, MvPolynomial.eval (orderedEdgePoint b src dst x e)
      (polynomialFromCoefficients D (fun d ↦ f (c, d))) = 0)
    (hbalance : b * Fintype.card V ≤ a * Fintype.card E + b * r) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range (Sum.elim x f))) ≤
      ((a * Fintype.card (BoundedMonomial (Fin b ⊕ Fin b) D) + b * r : ℕ) : Cardinal) := by
  have hcoords : ∀ e j, orderedEdgePoint b src dst x e j ∈
      IntermediateField.adjoin k (Set.range x) := by
    intro e j
    cases j with
    | inl j => exact IntermediateField.subset_adjoin k _ ⟨(src e, j), rfl⟩
    | inr j => exact IntermediateField.subset_adjoin k _ ⟨(dst e, j), rfl⟩
  have hbal : Fintype.card (V × Fin b) ≤ Fintype.card (Fin a) * Fintype.card E + b * r := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using hbalance
  simpa only [Fintype.card_fin] using trdeg_polynomial_incidence_le_of_balance
    D x (orderedEdgePoint b src dst x) hx hcoords hD f hf (b * r) hbal

section Union

variable {V E U J : Type*} [Fintype V] [Fintype E]

/-- The source vertex of a union edge, with its membership certificate. -/
def unionEdgeSrc (src dst : E → V) (roots : Finset U) (φ : J → V → U) (I : Finset J)
    (e : copyUnionEdges src dst φ I) : copyUnionVertices roots φ I :=
  ⟨e.val.1, (copyUnionEdges_endpoints src dst roots φ I e.property).1⟩

/-- The target vertex of a union edge, with its membership certificate. -/
def unionEdgeDst (src dst : E → V) (roots : Finset U) (φ : J → V → U) (I : Finset J)
    (e : copyUnionEdges src dst φ I) : copyUnionVertices roots φ I :=
  ⟨e.val.2, (copyUnionEdges_endpoints src dst roots φ I e.property).2⟩

/-- **Rooted-union G2.** The only combinatorial inequality supplied is
incident-edge balance of the original rooted graph. Balance of the entire
collision pattern and full rank of every polynomial evaluation system are
proved internally. The final budget is `P + b * #roots`. -/
theorem trdeg_rooted_copy_union_incidence_le
    {k L : Type*} [Field k] [Field L] [Algebra k L]
    (src dst : E → V) (hedge : Function.Injective (fun e ↦ (src e, dst e)))
    (R : Finset V) (a b D : ℕ)
    (hbalance : ∀ S : Finset V, Disjoint S R →
      b * S.card ≤ a * (incidentEdgeSet src dst S).card)
    (roots : Finset U) (φ : J → V → U)
    (hφ : ∀ i, Function.Injective (φ i))
    (hroots : ∀ i v, v ∈ R → φ i v ∈ roots)
    (I : Finset J) (hD : I.card * Fintype.card E - 1 ≤ D)
    (x : copyUnionVertices roots φ I × Fin b → L)
    (hx : Function.Injective (orderedEdgePoint b
      (unionEdgeSrc src dst roots φ I) (unionEdgeDst src dst roots φ I) x))
    (f : Fin a × BoundedMonomial (Fin b ⊕ Fin b) D → L)
    (hf : ∀ c e, MvPolynomial.eval
      (orderedEdgePoint b (unionEdgeSrc src dst roots φ I) (unionEdgeDst src dst roots φ I) x e)
      (polynomialFromCoefficients D (fun d ↦ f (c, d))) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range (Sum.elim x f))) ≤
      ((a * Fintype.card (BoundedMonomial (Fin b ⊕ Fin b) D) + b * roots.card : ℕ) : Cardinal) := by
  have hb := rooted_copy_union_balance src dst hedge R a b hbalance roots φ hφ hroots I
  have he := copyUnionEdges_card_le src dst φ I
  have hD' : Fintype.card (copyUnionEdges src dst φ I) - 1 ≤ D := by
    rw [Fintype.card_coe]
    omega
  exact trdeg_graph_incidence_le a b roots.card D
    (unionEdgeSrc src dst roots φ I) (unionEdgeDst src dst roots φ I) x hx hD' f hf
    (by simpa only [Fintype.card_coe] using hb)

end Union

end Erdos571Lower
