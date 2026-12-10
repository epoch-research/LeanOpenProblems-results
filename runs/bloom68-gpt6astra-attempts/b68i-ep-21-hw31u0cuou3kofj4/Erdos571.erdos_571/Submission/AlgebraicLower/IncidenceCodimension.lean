import Submission.AlgebraicLower.EmbeddingIncidence

/-!
# From proved linear/polynomial incidence charts to bad-fiber codimension

`ConstructibleCodimension` already proves the generic-field iteration (G3).
Here its G2 hypothesis is discharged from concrete chart data: positions,
coefficients, full-rank linear equations, and balance. A second interface
uses actual polynomial equations and discharges full rank by interpolation.
Neither interface assumes a dimension or codimension conclusion.
-/

noncomputable section

namespace Erdos571Lower

open PrimeSpectrum

universe u v w t

/-- Algebraic data of one incidence chart. The chart may repeat or discard
coordinate values; all coordinates being bounded must occur in the chart.
The numbers of positions and constraints can vary with the collision pattern. -/
structure LinearIncidenceChart (k : Type u) [Field k]
    {L : Type v} [Field L] [Algebra k L] {δ : Type w} (z : δ → L) (P B : ℕ) where
  positionsCount : ℕ
  constraintsCount : ℕ
  positions : Fin positionsCount → L
  coefficients : Fin P → L
  matrix : Matrix (Fin constraintsCount) (Fin P)
    (IntermediateField.adjoin k (Set.range positions))
  onto : Function.Surjective matrix.mulVecLin
  equations : ∀ i, ∑ j, matrix i j • coefficients j = 0
  coordinates : Set.range z ⊆ Set.range (Sum.elim positions coefficients)
  balance : positionsCount ≤ constraintsCount + B

/-- G2 is a theorem about the chart, not a field in the chart structure. -/
theorem LinearIncidenceChart.rankLE {k : Type u} [Field k]
    {L : Type v} [Field L] [Algebra k L] {δ : Type w} {z : δ → L} {P B : ℕ}
    (C : LinearIncidenceChart k z P B) : PointRankLE k z (P + B) := by
  simpa only [Fintype.card_fin] using PointRankLE.of_linear_incidence z C.positions
    C.matrix C.onto C.coefficients C.equations C.coordinates B
    (by simpa only [Fintype.card_fin] using C.balance)

/-- A polynomial chart has actual coefficient variables and evaluation
equations. Interpolation, rather than a rank hypothesis, supplies G2. -/
structure PolynomialIncidenceChart (k : Type u) [Field k]
    {L : Type v} [Field L] [Algebra k L] {δ : Type w} (z : δ → L)
    (η : Type t) [Finite η] (a D B : ℕ) where
  positionsCount : ℕ
  nodesCount : ℕ
  positions : Fin positionsCount → L
  nodes : Fin nodesCount → η → L
  distinct : Function.Injective nodes
  nodeCoordinates : ∀ i j, nodes i j ∈ IntermediateField.adjoin k (Set.range positions)
  degree : nodesCount - 1 ≤ D
  coefficients : Fin a × BoundedMonomial η D → L
  equations : ∀ c i, MvPolynomial.eval (nodes i)
    (polynomialFromCoefficients D (fun d ↦ coefficients (c, d))) = 0
  coordinates : Set.range z ⊆ Set.range (Sum.elim positions coefficients)
  balance : positionsCount ≤ a * nodesCount + B

/-- Polynomial G2, including interpolation, for one chart. -/
theorem PolynomialIncidenceChart.rankLE {k : Type u} [Field k]
    {L : Type v} [Field L] [Algebra k L] {δ : Type w} {z : δ → L}
    {η : Type t} [Finite η] {a D B : ℕ}
    (C : PolynomialIncidenceChart k z η a D B) :
    PointRankLE k z (a * Fintype.card (BoundedMonomial η D) + B) := by
  apply PointRankLE.of_trdeg
  have ht := trdeg_polynomial_incidence_le_of_balance D C.positions C.nodes C.distinct
    C.nodeCoordinates (by simpa only [Fintype.card_fin] using C.degree)
    C.coefficients C.equations B (by simpa only [Fintype.card_fin] using C.balance)
  have hs := IntermediateField.adjoin.mono k _ _ C.coordinates
  exact (trdeg_le_of_injective (IntermediateField.inclusion hs)
    (IntermediateField.inclusion hs).injective).trans
    (by simpa only [Fintype.card_fin] using ht)

/-- The G2 contract follows from concrete linear charts at every incidence
point in every algebraically closed extension. -/
theorem FiberPowerRankLE.of_linear_charts {k : Type u} [Field k]
    {n s P B : ℕ} {σ : Type w}
    {D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ))}
    (h : ∀ (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L],
      ∀ (x : Fin n → L) (xs : Fin s → σ → L),
        (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom L) x)) →
        Nonempty (LinearIncidenceChart k (FiberPowerPoint x xs) P B)) :
    FiberPowerRankLE.{u,v,w} k D s (P + B) := by
  intro L _ _ _ x xs hxs
  exact (h L x xs hxs).some.rankLE

/-- The polynomial version needs no matrix-rank hypothesis. -/
theorem FiberPowerRankLE.of_polynomial_charts {k : Type u} [Field k]
    {n s a d B : ℕ} {σ : Type w} {η : Type t} [Finite η]
    {D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ))}
    (h : ∀ (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L],
      ∀ (x : Fin n → L) (xs : Fin s → σ → L),
        (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom L) x)) →
        Nonempty (PolynomialIncidenceChart k (FiberPowerPoint x xs) η a d B)) :
    FiberPowerRankLE.{u,v,w} k D s (a * Fintype.card (BoundedMonomial η d) + B) := by
  intro L _ _ _ x xs hxs
  exact (h L x xs hxs).some.rankLE

/-- Additive G3, avoiding truncated subtraction: at an actually bad parameter
point, the parameter-field trdeg plus `s` is at most the incidence budget. -/
theorem infiniteFiberData_trdeg_add_le {k : Type u} [Field k]
    {n s N : ℕ} {σ : Type w} [Fintype σ]
    {D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ))}
    (hG2 : FiberPowerRankLE.{u,v,w} k D s N)
    {K : Type v} [Field K] [Algebra k K] [IsAlgClosed K]
    (x : Fin n → K)
    (hx : x ∈ GeometricPoints (infiniteFiberData D) (Int.castRingHom K)) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + (s : Cardinal) ≤
      (N : Cardinal) := by
  have hs : s ≤ N := by
    simpa using infiniteFiberData_independent_card_le hG2 x hx
      (fun i : Fin 0 ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) algebraicIndependent_empty_type
  calc
    _ ≤ ((N - s : ℕ) : Cardinal) + (s : Cardinal) :=
      add_le_add (infiniteFiberData_trdeg_le hG2 x hx) le_rfl
    _ = (N : Cardinal) := by rw [← Nat.cast_add, Nat.sub_add_cancel hs]

/-- Complete linear G2-to-G3 interface. Only concrete chart data is supplied;
the rank budget and the `s` steps of independent generic growth are proved. -/
theorem infiniteFiberData_trdeg_le_of_linear_charts {k : Type u} [Field k]
    {n s P B : ℕ} {σ : Type w} [Fintype σ]
    {D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ))}
    (h : ∀ (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L],
      ∀ (x : Fin n → L) (xs : Fin s → σ → L),
        (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom L) x)) →
        Nonempty (LinearIncidenceChart k (FiberPowerPoint x xs) P B))
    {K : Type v} [Field K] [Algebra k K] [IsAlgClosed K]
    (x : Fin n → K)
    (hx : x ∈ GeometricPoints (infiniteFiberData D) (Int.castRingHom K)) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) ≤
      ((P + B - s : ℕ) : Cardinal) :=
  infiniteFiberData_trdeg_le (FiberPowerRankLE.of_linear_charts h) x hx

/-- Polynomial G2-to-G3, giving `P + B - s` for
`P = a * #{monomials of degree at most d}`. -/
theorem infiniteFiberData_trdeg_le_of_polynomial_charts {k : Type u} [Field k]
    {n s a d B : ℕ} {σ : Type w} [Fintype σ] {η : Type t} [Finite η]
    {D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ))}
    (h : ∀ (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L],
      ∀ (x : Fin n → L) (xs : Fin s → σ → L),
        (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom L) x)) →
        Nonempty (PolynomialIncidenceChart k (FiberPowerPoint x xs) η a d B))
    {K : Type v} [Field K] [Algebra k K] [IsAlgClosed K]
    (x : Fin n → K)
    (hx : x ∈ GeometricPoints (infiniteFiberData D) (Int.castRingHom K)) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) ≤
      ((a * Fintype.card (BoundedMonomial η d) + B - s : ℕ) : Cardinal) :=
  infiniteFiberData_trdeg_le (FiberPowerRankLE.of_polynomial_charts h) x hx

/-- The G2 contract for any fixed constructible family whose incidence points
encode actual rooted embeddings. The only combinatorial budget hypothesis is
incident-edge balance of the original seed, not of its unions. -/
theorem FiberPowerRankLE.of_rooted_embedding_charts
    {k : Type u} [Field k] {n s a b d : ℕ} {σ : Type w}
    {V E : Type t} [Fintype V] [Fintype E]
    {D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ))}
    (src dst : E → V) (hedge : Function.Injective (fun e ↦ (src e, dst e)))
    (R : Finset V)
    (hbalance : ∀ S : Finset V, Disjoint S R →
      b * S.card ≤ a * (incidentEdgeSet src dst S).card)
    (hd : s * Fintype.card E - 1 ≤ d)
    (h : ∀ (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L],
      ∀ (x : Fin n → L) (xs : Fin s → σ → L),
        (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom L) x)) →
        Nonempty (RootedEmbeddingIncidenceChart (FiberPowerPoint x xs) src dst R a b d s)) :
    FiberPowerRankLE.{u,v,w} k D s
      (a * Fintype.card (BoundedMonomial (Fin b ⊕ Fin b) d) + b * R.card) := by
  intro L _ _ _ x xs hxs
  exact (h L x xs hxs).some.rankLE hedge hbalance hd

/-- **Rooted-embedding G2 + G3.** A geometrically bad coefficient/root point
has transcendence degree at most `P + b*r - s`, where `P` is exactly the number
of sampled polynomial coefficients. The generic-point iteration is proved in
`ConstructibleCodimension`; all incidence budgets are discharged here from
ordinary rooted embeddings and interpolation. -/
theorem infiniteFiberData_trdeg_le_of_rooted_embedding_charts
    {k : Type u} [Field k] {n s a b d : ℕ} {σ : Type w} [Fintype σ]
    {V E : Type t} [Fintype V] [Fintype E]
    {D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ))}
    (src dst : E → V) (hedge : Function.Injective (fun e ↦ (src e, dst e)))
    (R : Finset V)
    (hbalance : ∀ S : Finset V, Disjoint S R →
      b * S.card ≤ a * (incidentEdgeSet src dst S).card)
    (hd : s * Fintype.card E - 1 ≤ d)
    (h : ∀ (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L],
      ∀ (x : Fin n → L) (xs : Fin s → σ → L),
        (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom L) x)) →
        Nonempty (RootedEmbeddingIncidenceChart (FiberPowerPoint x xs) src dst R a b d s))
    {K : Type v} [Field K] [Algebra k K] [IsAlgClosed K]
    (x : Fin n → K)
    (hx : x ∈ GeometricPoints (infiniteFiberData D) (Int.castRingHom K)) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) ≤
      ((a * Fintype.card (BoundedMonomial (Fin b ⊕ Fin b) d) + b * R.card - s : ℕ) : Cardinal) :=
  infiniteFiberData_trdeg_le
    (FiberPowerRankLE.of_rooted_embedding_charts src dst hedge R hbalance hd h) x hx

end Erdos571Lower
