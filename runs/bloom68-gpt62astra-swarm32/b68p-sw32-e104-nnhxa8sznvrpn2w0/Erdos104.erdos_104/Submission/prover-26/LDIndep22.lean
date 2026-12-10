import FormalConjecturesUtil

/-! # Algebraic independence over a linearly disjoint intermediate field -/

namespace Erdos104.PairedRank

open MvPolynomial

variable {k : Type*} {E : Type*} [Field k] [Field E] [Algebra k E]
variable {A B : IntermediateField k E}

/-- A family in `A` that is algebraically independent over `k` remains so over `B`
when `A` and `B` are linearly disjoint over `k`. -/
theorem algebraicIndependent_of_linearDisjoint (h : A.LinearDisjoint B) {ι : Type*} {x : ι → E}
    (hxA : ∀ i, x i ∈ A) (hx : AlgebraicIndependent k x) : AlgebraicIndependent B x := by
  let y (i : ι) : A := ⟨x i, hxA i⟩
  have hy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp A.val hx
  -- The evaluated monomials are linearly independent in `A` over `k`.
  have hm := (basisMonomials ι k).linearIndependent.map' (aeval (R := k) y).toLinearMap
    (LinearMap.ker_eq_bot.mpr hy)
  -- Over `B` these are the images of a basis under polynomial evaluation at `x`.
  apply LinearMap.injective_of_linearIndependent (f := (aeval (R := B) x).toLinearMap)
    (basisMonomials ι B).span_eq
  simpa [Function.comp_def, aeval_monomial, Finsupp.prod, y] using h.linearIndependent_left hm

/-- In particular, an element of `A` transcendental over `k` is transcendental over `B`. -/
theorem transcendental_of_linearDisjoint (h : A.LinearDisjoint B) {a : E}
    (haA : a ∈ A) (ha : Transcendental k a) : Transcendental B a :=
  (algebraicIndependent_of_linearDisjoint h (x := fun _ : Unit ↦ a) (fun _ ↦ haA)
    (algebraicIndependent_unique_type_iff.mpr ha)).transcendental ()

end Erdos104.PairedRank
