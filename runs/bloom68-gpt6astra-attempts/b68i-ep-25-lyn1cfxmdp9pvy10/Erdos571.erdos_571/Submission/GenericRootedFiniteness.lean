import Submission.RootedFiberConstraints

/-!
# Generic edge polynomials have finite rooted-copy fibers

The degree is fixed before any uniform fiber bound is chosen. An infinite
constructible fiber would supply `b * r + 1` successively transcendental
points. Balanced overlap counting and interpolation bound the transcendence
degree of their joint field by the number of coefficients plus `b * r`, a
contradiction. All vertex identifications take place in the tagged host.
-/

namespace Erdos571Proof
namespace RootedGraph

open MvPolynomial

variable {R U k K : Type*} (F : RootedGraph R U)

section Flattening

variable [CommSemiring K] (fc : F.Bicoloring) {a b d : ℕ}
  (c : PolynomialCoeffIndex a (2 * b) d → K) (w : R → Fin b → K)

/-- Currying identifies the affine-coordinate fiber with the rooted-copy fiber. -/
theorem curry_image_pointFiber_rootFiberFamily :
    Function.curry '' pointFiber (F.rootFiberFamily fc a b d)
      (Sum.elim c (Function.uncurry w)) = F.rootFiber fc a b d c w := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨Function.uncurry x, hx, rfl⟩

/-- Finiteness is unchanged by flattening the nonroot coordinates. -/
theorem pointFiber_rootFiberFamily_finite_iff :
    (pointFiber (F.rootFiberFamily fc a b d) (Sum.elim c (Function.uncurry w))).Finite ↔
      (F.rootFiber fc a b d c w).Finite := by
  rw [← F.curry_image_pointFiber_rootFiberFamily fc c w]
  exact (Set.finite_image_iff (Equiv.curry U (Fin b) K).injective.injOn).symm

/-- The cardinality of a rooted fiber agrees with its affine-coordinate version. -/
theorem pointFiber_rootFiberFamily_ncard :
    (pointFiber (F.rootFiberFamily fc a b d) (Sum.elim c (Function.uncurry w))).ncard =
      (F.rootFiber fc a b d c w).ncard := by
  rw [← F.curry_image_pointFiber_rootFiberFamily fc c w]
  exact (Set.ncard_image_of_injective _ (Equiv.curry U (Fin b) K).injective).symm

end Flattening

variable [Fintype R] [Fintype U]

/-- The degree fixed by the balanced-overlap argument, independently of the
later uniform bound on rooted copies. -/
noncomputable def genericRootedDegree : ℕ :=
  (F.edgeCount * Fintype.card R + 1) * F.edgeCount

variable [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Generic finiteness of every rooted fiber.** This is the actual overlap /
transcendence argument, not an assumption about generic fibers. The degree may
be any number at least `genericRootedDegree`. Neither connectedness nor
positivity of the graph parameters is needed for this conclusion. -/
theorem rootFiber_finite_of_algebraicIndependent
    (fc : F.Bicoloring) (hF : F.Balanced)
    (hK : Cardinal.aleph0 ≤ Algebra.trdeg k K)
    {d : ℕ} (hd : F.genericRootedDegree ≤ d)
    (c : PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount) d → K)
    (hc : AlgebraicIndependent k c) (w : R → Fin F.edgeCount → K) :
    (F.rootFiber fc (Fintype.card U) F.edgeCount d c w).Finite := by
  classical
  by_contra hinfinite
  let a := Fintype.card U
  let b := F.edgeCount
  let s := b * Fintype.card R + 1
  let A : Set K := Set.range c ∪ Set.range (Function.uncurry w)
  have hA : A.Finite := (Set.finite_range c).union (Set.finite_range _)
  have hflat : (pointFiber (F.rootFiberFamily fc a b d)
      (Sum.elim c (Function.uncurry w))).Infinite := by
    intro h
    exact hinfinite ((F.pointFiber_rootFiberFamily_finite_iff fc c w).mp h)
  have hfamily := F.isPointConstructible_rootFiberFamily (K := K) fc a b d
  obtain ⟨x, hx, ht⟩ := hfamily.exists_finite_mem_fiber_transcendental_coordinates hK
    (Sum.elim c (Function.uncurry w)) hflat s hA
  have hx' (i : Fin s) : Function.curry (x i) ∈ F.rootFiber fc a b d c w := hx i
  let f (i : Fin s) : R ⊕ U ↪ Bool × (Fin b → K) :=
    ⟨F.fiberVertex fc w (Function.curry (x i)), (hx' i).1⟩
  let W (r : R) : Bool × (Fin b → K) := (fc (.inl r), w r)
  have hw (i : Fin s) (r : R) : f i (.inl r) = W r := rfl
  have hf (i : Fin s) (v v' : R ⊕ U) (hv : F.graph.Adj v v') :
      (algebraicGraph a b d c).Adj (f i v) (f i v') :=
    ((F.mem_rootFiber_iff_map_adj fc c w _).mp (hx' i)).2 v v' hv
  let S := coordinateValues (vertexUnion Finset.univ f W) Prod.snd
  have hS : S.card ≤ b * (Fintype.card R + (nonrootUnion Finset.univ f).card) := by
    simpa only [Fintype.card_fin] using
      vertexUnion_coordinateValues_card_le Finset.univ f W Prod.snd
  obtain ⟨hbalance, hedges⟩ := hF.overlap_bounds_fin f W hw
  have hedgedeg : (F.edgeUnion Finset.univ f).card - 1 ≤ d := by
    have hsd : s * F.edgeCount ≤ d := hd
    omega
  obtain ⟨hrank, hupper⟩ := F.edgeUnion_coefficient_constraints (k := k) c
    Finset.univ f W (fun i _ => hw i) (fun i _ => hf i) hedgedeg
  let E := IntermediateField.adjoin k ((S : Set K) ∪ Set.range c)
  have hcoeff (i) : c i ∈ E :=
    IntermediateField.subset_adjoin k _ (Or.inr (Set.mem_range_self i))
  have hcoords (i : Fin s) (j : U × Fin b) : x i j ∈ E := by
    apply IntermediateField.subset_adjoin k _
    apply Or.inl
    exact (mem_coordinateValues _ _ _).mpr
      ⟨f i (.inr j.1), copy_mem_vertexUnion Finset.univ f W
        (fun i _ => hw i) (Finset.mem_univ i) (.inr j.1), j.2, rfl⟩
  have hlower := card_add_le_trdeg_of_transcendental_earlierCoordinates hc
    (show Set.range c ⊆ A from Set.subset_union_left) ht E hcoeff hcoords
  have hnat : a * Fintype.card (BoundedMonomial (2 * b) d) + s ≤
      S.card + (a * Fintype.card (BoundedMonomial (2 * b) d) -
        a * (F.edgeUnion Finset.univ f).card) := by
    exact Nat.cast_le.mp (by
      simpa only [card_polynomialCoeffIndex] using hlower.trans hupper)
  change a * (F.edgeUnion Finset.univ f).card ≤
    a * Fintype.card (BoundedMonomial (2 * b) d) at hrank
  have hcancel := Nat.sub_add_cancel hrank
  change b * (nonrootUnion Finset.univ f).card ≤
    a * (F.edgeUnion Finset.univ f).card at hbalance
  rw [Nat.mul_add] at hS
  dsimp only [s] at hnat
  omega

/-- Generic finiteness at the canonical degree `(b * r + 1) * b`. -/
theorem generic_rootFiber_finite
    (fc : F.Bicoloring) (hF : F.Balanced)
    (hK : Cardinal.aleph0 ≤ Algebra.trdeg k K)
    (c : PolynomialCoeffIndex (Fintype.card U) (2 * F.edgeCount)
      F.genericRootedDegree → K)
    (hc : AlgebraicIndependent k c) (w : R → Fin F.edgeCount → K) :
    (F.rootFiber fc (Fintype.card U) F.edgeCount F.genericRootedDegree c w).Finite :=
  F.rootFiber_finite_of_algebraicIndependent fc hF hK le_rfl c hc w

end RootedGraph
end Erdos571Proof
