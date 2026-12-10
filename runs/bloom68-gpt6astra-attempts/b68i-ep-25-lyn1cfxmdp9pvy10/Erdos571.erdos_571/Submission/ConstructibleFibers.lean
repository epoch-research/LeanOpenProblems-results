import FormalConjecturesUtil
import Submission.ConstructiblePoints

/-!
# Uniform bounds for finite constructible fibers

A constructible family over one fixed algebraically closed field has a uniform
bound on the cardinalities of its finite fibers (`uniform_finite_fiber_bound`).

For scalar fibers, write each defining polynomial as a univariate polynomial
with polynomial coefficients in the parameters. Specializing these coefficients
cannot increase the degree. A basic constructible scalar fiber either has a
nonzero equality, and hence boundedly many roots, or is empty or cofinite.
Chevalley's theorem applied to the whole family gives this scalar bound for
each coordinate projection. The fiber embeds in the product of its coordinate
projections.
-/

namespace Erdos571Proof

open MvPolynomial PrimeSpectrum

variable {K σ τ ι : Type*} [Field K]

/-- The fiber of a set of tuples over its first block of coordinates. -/
def pointFiber (S : Set ((σ ⊕ τ) → K)) (z : σ → K) : Set (τ → K) :=
  {x | Sum.elim z x ∈ S}

/-- A scalar fiber, identifying `Unit → K` with `K`. -/
def scalarFiber (S : Set ((σ ⊕ Unit) → K)) (z : σ → K) : Set K :=
  {t | Sum.elim z (fun _ ↦ t) ∈ S}

/-- Regard a polynomial in parameters and one scalar as a univariate polynomial
whose coefficients are polynomials in the parameters. This is done *before*
choosing any parameter values. -/
noncomputable def scalarPolynomial :
    MvPolynomial (σ ⊕ Unit) K →+* Polynomial (MvPolynomial σ K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Sum.elim (fun i ↦ Polynomial.C (MvPolynomial.X i)) (fun _ ↦ Polynomial.X))

/-- Specialize the parameter coefficients, leaving the scalar variable free. -/
noncomputable def specializeScalar (z : σ → K) (p : MvPolynomial (σ ⊕ Unit) K) :
    Polynomial K :=
  (scalarPolynomial p).map (MvPolynomial.eval z)

@[simp]
theorem eval_specializeScalar (z : σ → K) (t : K)
    (p : MvPolynomial (σ ⊕ Unit) K) :
    Polynomial.eval t (specializeScalar z p) =
      MvPolynomial.eval (Sum.elim z (fun _ ↦ t)) p := by
  have h : (Polynomial.evalRingHom t).comp
      ((Polynomial.mapRingHom (MvPolynomial.eval z)).comp scalarPolynomial) =
      MvPolynomial.eval (Sum.elim z (fun _ ↦ t)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [scalarPolynomial]
    · intro i
      cases i <;> simp [scalarPolynomial]
  exact DFunLike.congr_fun h p

/-- Specialization cannot increase the univariate degree. -/
theorem natDegree_specializeScalar_le (z : σ → K)
    (p : MvPolynomial (σ ⊕ Unit) K) :
    (specializeScalar z p).natDegree ≤ (scalarPolynomial p).natDegree :=
  Polynomial.natDegree_map_le

/-- A basic univariate constructible condition is either finite with an explicit
root bound, or cofinite. No algebraic closure assumption is needed here. -/
theorem polynomial_conditions_finite_or_cofinite [Fintype ι]
    (g : ι → Polynomial K) (h : Polynomial K) :
    (Set.Finite {t | (∀ i, (g i).eval t = 0) ∧ h.eval t ≠ 0} ∧
      {t | (∀ i, (g i).eval t = 0) ∧ h.eval t ≠ 0}.ncard ≤ ∑ i, (g i).natDegree) ∨
      Set.Finite {t | ¬ ((∀ i, (g i).eval t = 0) ∧ h.eval t ≠ 0)} := by
  classical
  by_cases hg : ∃ i, g i ≠ 0
  · obtain ⟨i, hi⟩ := hg
    have hsub : {t | (∀ j, (g j).eval t = 0) ∧ h.eval t ≠ 0} ⊆
        (g i).rootSet K := by
      intro t ht
      rw [Polynomial.mem_rootSet_of_ne hi]
      simpa using ht.1 i
    refine Or.inl ⟨((g i).rootSet_finite K).subset hsub, ?_⟩
    calc
      _ ≤ ((g i).rootSet K).ncard := Set.ncard_le_ncard hsub ((g i).rootSet_finite K)
      _ ≤ (g i).natDegree := (g i).ncard_rootSet_le K
      _ ≤ ∑ j, (g j).natDegree := Finset.single_le_sum
        (f := fun j ↦ (g j).natDegree) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  · push Not at hg
    by_cases hh : h = 0
    · left
      simp [hg, hh]
    · right
      simpa [hg, Polynomial.IsRoot] using
        (Polynomial.finite_setOfPred_isRoot hh)

private def basicScalarFiber (B : BasicConstructibleSetData (MvPolynomial (σ ⊕ Unit) K))
    (z : σ → K) : Set K :=
  {t | pointToPoint (k := K) (Sum.elim z (fun _ ↦ t)) ∈ B.toSet}

private noncomputable def basicScalarBound
    (B : BasicConstructibleSetData (MvPolynomial (σ ⊕ Unit) K)) : ℕ :=
  ∑ i, (scalarPolynomial (B.g i)).natDegree

private theorem basicScalarFiber_dichotomy
    (B : BasicConstructibleSetData (MvPolynomial (σ ⊕ Unit) K)) (z : σ → K) :
    ((basicScalarFiber B z).Finite ∧
      (basicScalarFiber B z).ncard ≤ basicScalarBound B) ∨
      (basicScalarFiber B z)ᶜ.Finite := by
  have he : basicScalarFiber B z =
      {t | (∀ i, (specializeScalar z (B.g i)).eval t = 0) ∧
        (specializeScalar z B.f).eval t ≠ 0} := by
    ext t
    simp [basicScalarFiber, basic_mem_point_iff]
  rw [he]
  rcases polynomial_conditions_finite_or_cofinite
      (fun i ↦ specializeScalar z (B.g i)) (specializeScalar z B.f) with h | h
  · left
    refine ⟨h.1, h.2.trans ?_⟩
    exact Finset.sum_le_sum fun i _ ↦ natDegree_specializeScalar_le z (B.g i)
  · exact Or.inr h

namespace IsPointConstructible

/-- A scalar constructible family has a *uniform* finite/cofinite dichotomy.
The bound is independent of the values of its parameters. This statement even
holds over fields that are not algebraically closed. -/
theorem uniform_scalar_fiber_dichotomy {S : Set ((σ ⊕ Unit) → K)}
    (hS : IsPointConstructible S) :
    ∃ C : ℕ, ∀ z : σ → K,
      ((scalarFiber S z).Finite ∧ (scalarFiber S z).ncard ≤ C) ∨
        (scalarFiber S z)ᶜ.Finite := by
  classical
  obtain ⟨D, rfl⟩ := hS
  refine ⟨∑ B ∈ D, basicScalarBound B, fun z ↦ ?_⟩
  have he : scalarFiber {x | pointToPoint (k := K) x ∈ D.toSet} z =
      ⋃ B ∈ D, basicScalarFiber B z := by
    ext t
    simp [scalarFiber, basicScalarFiber, ConstructibleSetData.toSet]
  rw [he]
  by_cases hc : ∃ B ∈ D, (basicScalarFiber B z)ᶜ.Finite
  · obtain ⟨B, hBD, hB⟩ := hc
    right
    refine hB.subset ?_
    intro t ht htB
    exact ht (Set.mem_iUnion₂.mpr ⟨B, hBD, htB⟩)
  · have hB (B) (hBD : B ∈ D) :
        (basicScalarFiber B z).Finite ∧
          (basicScalarFiber B z).ncard ≤ basicScalarBound B :=
      (basicScalarFiber_dichotomy B z).resolve_right (fun h ↦ hc ⟨B, hBD, h⟩)
    refine Or.inl ⟨D.finite_toSet.biUnion (fun B hBD ↦ (hB B hBD).1), ?_⟩
    exact (D.set_ncard_biUnion_le (fun B ↦ basicScalarFiber B z)).trans
      (Finset.sum_le_sum fun B hBD ↦ (hB B hBD).2)

/-- Finite scalar fibers have uniformly bounded cardinality over an infinite
field. Algebraic closure is needed only later, for coordinate projection. -/
theorem uniform_finite_scalar_fiber_bound [Infinite K]
    {S : Set ((σ ⊕ Unit) → K)} (hS : IsPointConstructible S) :
    ∃ C : ℕ, ∀ z : σ → K,
      (scalarFiber S z).Finite → (scalarFiber S z).ncard ≤ C := by
  obtain ⟨C, hC⟩ := hS.uniform_scalar_fiber_dichotomy
  refine ⟨C, fun z hz ↦ ?_⟩
  rcases hC z with h | h
  · exact h.2
  · exact (Set.infinite_of_finite_compl h hz).elim

/-- Every scalar constructible fiber is finite or cofinite. -/
theorem scalar_fiber_finite_or_cofinite {S : Set ((σ ⊕ Unit) → K)}
    (hS : IsPointConstructible S) (z : σ → K) :
    (scalarFiber S z).Finite ∨ (scalarFiber S z)ᶜ.Finite := by
  obtain ⟨C, hC⟩ := hS.uniform_scalar_fiber_dichotomy
  exact (hC z).imp And.left id

end IsPointConstructible

/-- Project a family to its parameter coordinates and one scalar coordinate.
The projection is performed on the entire family, not on each fiber separately. -/
def coordinateProjectionFamily (S : Set ((σ ⊕ τ) → K)) (j : τ) :
    Set ((σ ⊕ Unit) → K) :=
  (fun y ↦ Sum.elim (fun i ↦ y (Sum.inl i)) (fun _ : Unit ↦ y (Sum.inr j))) '' S

omit [Field K] in
/-- Taking a scalar fiber of a coordinate projection is the same as projecting
the original fiber to that coordinate. -/
@[simp]
theorem scalarFiber_coordinateProjectionFamily (S : Set ((σ ⊕ τ) → K))
    (j : τ) (z : σ → K) :
    scalarFiber (coordinateProjectionFamily S j) z =
      (fun x : τ → K ↦ x j) '' pointFiber S z := by
  ext t
  constructor
  · rintro ⟨y, hy, hyt⟩
    refine ⟨fun k ↦ y (Sum.inr k), ?_, ?_⟩
    · change Sum.elim z (fun k ↦ y (Sum.inr k)) ∈ S
      have he : Sum.elim z (fun k ↦ y (Sum.inr k)) = y := by
        funext i
        cases i with
        | inl i => exact (congrFun hyt (Sum.inl i)).symm
        | inr i => rfl
      rwa [he]
    · exact congrFun hyt (Sum.inr ())
  · rintro ⟨x, hx, hxt⟩
    refine ⟨Sum.elim z x, hx, ?_⟩
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact hxt

omit [Field K] in
/-- A finite set of tuples embeds in the product of its coordinate images.
This also handles an empty coordinate type: the product is then one. -/
theorem ncard_le_prod_coordinate_images [Fintype τ] {T : Set (τ → K)}
    (hT : T.Finite) :
    T.ncard ≤ ∏ j, ((fun x : τ → K ↦ x j) '' T).ncard := by
  classical
  let U (j : τ) : Set K := (fun x : τ → K ↦ x j) '' T
  let : ∀ j, Fintype (U j) := fun j ↦ (hT.image (fun x ↦ x j)).fintype
  let f : T → (j : τ) → U j := fun x j ↦ ⟨x.1 j, ⟨x.1, x.2, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun hxy j)
  have hcard := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_pi, Nat.card_coe_set_eq] using hcard

namespace IsPointConstructible

/-- The family of parameter/coordinate pairs is constructible by Chevalley. -/
theorem coordinate_projection [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set ((σ ⊕ τ) → K)} (hS : IsPointConstructible S) (j : τ) :
    IsPointConstructible (coordinateProjectionFamily S j) := by
  have h := hS.polynomial_image
    (Sum.elim (fun i : σ ↦ X (Sum.inl i)) (fun _ : Unit ↦ X (Sum.inr j)))
  convert h using 1
  unfold coordinateProjectionFamily
  congr 1
  funext y i
  cases i <;> simp

/-- **Uniform finite-fiber bound for constructible families.**

Fix one algebraically closed field and a constructible set in a product of two
finite coordinate spaces. There is a single natural number bounding the
cardinality of every finite fiber over the first coordinate space.

The proof applies Chevalley once to each coordinate projection of the whole
family, uses the uniform scalar-fiber bound, and embeds the original fiber in
the product of its coordinate images. No dimension theory or Bézout theorem is
used. -/
theorem uniform_finite_fiber_bound [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set ((σ ⊕ τ) → K)} (hS : IsPointConstructible S) :
    ∃ C : ℕ, ∀ z : σ → K,
      Set.Finite {x : τ → K | Sum.elim z x ∈ S} →
        {x : τ → K | Sum.elim z x ∈ S}.ncard ≤ C := by
  classical
  let : Fintype τ := Fintype.ofFinite τ
  have hcoord (j : τ) := (hS.coordinate_projection j).uniform_finite_scalar_fiber_bound
  choose B hB using hcoord
  refine ⟨∏ j, B j, fun z hz ↦ ?_⟩
  change (pointFiber S z).ncard ≤ _
  have hp (j : τ) : ((fun x : τ → K ↦ x j) '' pointFiber S z).ncard ≤ B j := by
    have hfin : (scalarFiber (coordinateProjectionFamily S j) z).Finite := by
      rw [scalarFiber_coordinateProjectionFamily]
      exact hz.image (fun x ↦ x j)
    simpa only [scalarFiber_coordinateProjectionFamily] using hB j z hfin
  exact (ncard_le_prod_coordinate_images hz).trans (Finset.prod_le_prod' fun j _ ↦ hp j)

/-- A convenient version when every fiber is known to be finite. -/
theorem uniform_fiber_bound [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set ((σ ⊕ τ) → K)} (hS : IsPointConstructible S)
    (hfinite : ∀ z : σ → K, (pointFiber S z).Finite) :
    ∃ C : ℕ, ∀ z : σ → K, (pointFiber S z).ncard ≤ C := by
  obtain ⟨C, hC⟩ := hS.uniform_finite_fiber_bound
  exact ⟨C, fun z ↦ hC z (hfinite z)⟩

/-- An infinite fiber has an infinite, cofinite coordinate image. This is the
one-variable consequence of constructibility useful for selecting points in
infinite fibers while avoiding finitely many exceptional scalar values. -/
theorem infinite_fiber_has_cofinite_coordinate [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set ((σ ⊕ τ) → K)} (hS : IsPointConstructible S) (z : σ → K)
    (hz : (pointFiber S z).Infinite) :
    ∃ j : τ, ((fun x : τ → K ↦ x j) '' pointFiber S z).Infinite ∧
      ((fun x : τ → K ↦ x j) '' pointFiber S z)ᶜ.Finite := by
  classical
  have hn : ¬ ∀ j : τ, ((fun x : τ → K ↦ x j) '' pointFiber S z).Finite := by
    intro h
    apply hz
    refine (Set.Finite.pi h).subset ?_
    intro x hx j _
    exact ⟨x, hx, rfl⟩
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  have hd := (hS.coordinate_projection j).scalar_fiber_finite_or_cofinite z
  rw [scalarFiber_coordinateProjectionFamily] at hd
  exact ⟨j, hj, hd.resolve_left hj⟩

end IsPointConstructible

end Erdos571Proof
