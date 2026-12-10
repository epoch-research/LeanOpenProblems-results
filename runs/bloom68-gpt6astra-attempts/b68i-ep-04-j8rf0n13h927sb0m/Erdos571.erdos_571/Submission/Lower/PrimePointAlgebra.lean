import Mathlib

/-!
Algebraic certificates for prime-field upper bounds on a fixed closed locus.
This file is independent of the constructible-set bridge.  All coordinate algebras
and generic-point fields used here live in `Type 0`.
-/

noncomputable section

set_option maxHeartbeats 1000000

open scoped BigOperators

namespace Erdos571LowerAudit
namespace PrimePoint

open MvPolynomial

attribute [local instance 2000] IntermediateField.algebra'

/-- The closed locus defined by a finite list of integer polynomials. -/
def Equations {h : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ))
    {K : Type*} [CommRing K] (x : Fin h → K) : Prop :=
  ∀ f ∈ S, eval₂ (Int.castRingHom K) x f = 0

/-- The ideal of the same equations after extending scalars to `ℚ`. -/
def coordinateIdeal {h : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ)) :
    Ideal (MvPolynomial (Fin h) ℚ) :=
  Ideal.span (map (Int.castRingHom ℚ) '' (S : Set (MvPolynomial (Fin h) ℤ)))

/-- The rational coordinate algebra, including the possibly zero algebra. -/
abbrev CoordinateAlgebra {h : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ)) :=
  MvPolynomial (Fin h) ℚ ⧸ coordinateIdeal S

lemma aeval_int_map {h : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (x : Fin h → K) (f : MvPolynomial (Fin h) ℤ) :
    aeval x (map (Int.castRingHom ℚ) f) = eval₂ (Int.castRingHom K) x f := by
  simp only [aeval_def, eval₂_map]
  rw [RingHom.ext_int ((algebraMap ℚ K).comp (Int.castRingHom ℚ)) (Int.castRingHom K)]

lemma coordinateIdeal_le_ker {h : ℕ} {S : Finset (MvPolynomial (Fin h) ℤ)}
    {K : Type*} [CommRing K] [Algebra ℚ K] {x : Fin h → K}
    (hx : Equations S x) : coordinateIdeal S ≤ RingHom.ker (aeval x) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨f, hf, rfl⟩
  change aeval x (map (Int.castRingHom ℚ) f) = 0
  rw [aeval_int_map]
  exact hx f hf

/-- Evaluation at a point factors through the coordinate algebra. -/
def pointHom {h : ℕ} {S : Finset (MvPolynomial (Fin h) ℤ)}
    {K : Type*} [CommRing K] [Algebra ℚ K] {x : Fin h → K}
    (hx : Equations S x) : CoordinateAlgebra S →ₐ[ℚ] K :=
  Ideal.Quotient.liftₐ (coordinateIdeal S) (aeval x) (coordinateIdeal_le_ker hx)

lemma equations_of_hom {h : ℕ} {S : Finset (MvPolynomial (Fin h) ℤ)}
    {K : Type*} [CommRing K] [Algebra ℚ K]
    (φ : CoordinateAlgebra S →ₐ[ℚ] K) :
    Equations S (fun i => φ (Ideal.Quotient.mkₐ ℚ (coordinateIdeal S) (X i))) := by
  let x := fun i => φ (Ideal.Quotient.mkₐ ℚ (coordinateIdeal S) (X i))
  have heval : aeval x = φ.comp (Ideal.Quotient.mkₐ ℚ (coordinateIdeal S)) := by
    ext i
    simp [x]
  intro f hf
  rw [← aeval_int_map x f, heval, AlgHom.comp_apply]
  have hfI : map (Int.castRingHom ℚ) f ∈ coordinateIdeal S :=
    Ideal.subset_span ⟨f, hf, rfl⟩
  have hz : Ideal.Quotient.mkₐ ℚ (coordinateIdeal S)
      (map (Int.castRingHom ℚ) f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfI
  rw [hz, map_zero]

/-- An integral injective normalization has at most the geometric transcendence
bound many coordinates.  The point detecting its dimension is the fraction field
of a prime quotient lying over the zero ideal of the normalization ring. -/
theorem normalization_dimension_le {h d D : ℕ}
    (S : Finset (MvPolynomial (Fin h) ℤ))
    (hbound : ∀ (K : Type) [Field K] [CharZero K] [Algebra ℚ K] (x : Fin h → K),
      Equations S x → Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ D)
    (g : MvPolynomial (Fin d) ℚ →ₐ[ℚ] CoordinateAlgebra S)
    (hginj : Function.Injective g) (hgint : g.IsIntegral) : d ≤ D := by
  classical
  obtain ⟨q, hq⟩ := hgint.comap_surjective hginj
    (⟨⊥, inferInstance⟩ : PrimeSpectrum (MvPolynomial (Fin d) ℚ))
  have hqI : q.asIdeal.comap g.toRingHom = ⊥ := congrArg PrimeSpectrum.asIdeal hq
  let : q.asIdeal.IsPrime := q.isPrime
  let K := FractionRing (CoordinateAlgebra S ⧸ q.asIdeal)
  let : Algebra ℚ K := inferInstance
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let φ : CoordinateAlgebra S →ₐ[ℚ] K :=
    (IsScalarTower.toAlgHom ℚ (CoordinateAlgebra S ⧸ q.asIdeal) K).comp
      (Ideal.Quotient.mkₐ ℚ q.asIdeal)
  have hφg : Function.Injective (φ.comp g) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have hmem : g f ∈ q.asIdeal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply IsFractionRing.injective (CoordinateAlgebra S ⧸ q.asIdeal) K
      simpa [φ] using hf
    have : f ∈ (⊥ : Ideal (MvPolynomial (Fin d) ℚ)) := by
      rw [← hqI]
      exact hmem
    simpa using this
  let x : Fin h → K := fun i => φ (Ideal.Quotient.mkₐ ℚ (coordinateIdeal S) (X i))
  have hx : Equations S x := equations_of_hom φ
  let F := IntermediateField.adjoin ℚ (Set.range x)
  let xF : Fin h → F := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  choose r hr using fun j : Fin d =>
    Ideal.Quotient.mkₐ_surjective ℚ (coordinateIdeal S) (g (X j))
  let y : Fin d → F := fun j => aeval xF (r j)
  have heval : F.val.comp (aeval xF) = φ.comp (Ideal.Quotient.mkₐ ℚ (coordinateIdeal S)) := by
    ext i
    simp [xF, x]
  have hyval : F.val ∘ y = (φ.comp g) ∘ X := by
    funext j
    change F.val (aeval xF (r j)) = φ (g (X j))
    rw [← AlgHom.comp_apply, heval, AlgHom.comp_apply, hr j]
  have hy : AlgebraicIndependent ℚ y := by
    apply AlgebraicIndependent.of_comp F.val
    rw [hyval]
    exact (algebraicIndependent_X (Fin d) ℚ).map' hφg
  have hd : (d : Cardinal) ≤ Algebra.trdeg ℚ F := by
    simpa using hy.cardinalMk_le_trdeg
  have hD := hbound K x hx
  exact_mod_cast hd.trans hD

@[simp]
lemma pointHom_mk {h : ℕ} {S : Finset (MvPolynomial (Fin h) ℤ)}
    {K : Type*} [CommRing K] [Algebra ℚ K] {x : Fin h → K}
    (hx : Equations S x) (f : MvPolynomial (Fin h) ℚ) :
    pointHom hx (Ideal.Quotient.mkₐ ℚ (coordinateIdeal S) f) = aeval x f := rfl

/-- Denominators of a finite family of rational polynomial maps can be cleared
by one nonzero integer.  No equation certificates are cleared here. -/
lemma integer_polynomial_multiple {h d : ℕ} (r : Fin d → MvPolynomial (Fin h) ℚ) :
    ∃ (c : ℤ), c ≠ 0 ∧ ∃ π : Fin d → MvPolynomial (Fin h) ℤ,
      ∀ j, map (Int.castRingHom ℚ) (π j) = C (c : ℚ) * r j := by
  let : Algebra (MvPolynomial (Fin h) ℤ) (MvPolynomial (Fin h) ℚ) :=
    MvPolynomial.algebraMvPolynomial
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C (σ := Fin h))) r
  obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp hb
  choose π hπ using hb'
  refine ⟨c, nonZeroDivisors.ne_zero hc, π, ?_⟩
  intro j
  have hInt : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_def, map_C, hInt, Int.coe_castRingHom] using hπ j

/-- A fiber bound expressed without cardinalities, suitable for first-order
transfer.  Among any `B + 1` points of one fiber two coincide. -/
def FiberBound {h d : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ))
    (π : Fin d → MvPolynomial (Fin h) ℤ) (B : ℕ) (K : Type*) [CommRing K] : Prop :=
  ∀ x : Fin (B + 1) → Fin h → K,
    (∀ l, Equations S (x l)) →
    (∀ l j, eval₂ (Int.castRingHom K) (x l) (π j) =
      eval₂ (Int.castRingHom K) (x 0) (π j)) →
    ¬ Function.Injective x

/-- Root counting for finite lists of tuples, without assuming the field finite. -/
lemma not_injective_of_coordinate_roots {K I J : Type*} [Field K]
    [Fintype I] [Fintype J] (P : I → Polynomial K) (hP : ∀ i, P i ≠ 0)
    (x : J → I → K) (hx : ∀ j i, (P i).eval (x j i) = 0)
    (hcard : (∏ i, (P i).natDegree) < Fintype.card J) : ¬ Function.Injective x := by
  classical
  intro hinj
  let R : I → Finset K := fun i => (P i).roots.toFinset
  let f : J → (i : I) → ↥(R i) := fun j i =>
    ⟨x j i, by simpa [R] using (Polynomial.mem_roots (hP i)).mpr (hx j i)⟩
  have hf : Function.Injective f := by
    intro j k hjk
    apply hinj
    funext i
    exact congrArg Subtype.val (congrFun hjk i)
  have hc := Fintype.card_le_of_injective f hf
  have hroot (i : I) : (R i).card ≤ (P i).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P i))
  have hprod : Fintype.card ((i : I) → ↥(R i)) ≤ ∏ i, (P i).natDegree := by
    simp only [Fintype.card_pi, Fintype.card_coe]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hroot i)
  exact (Nat.not_lt_of_ge (hc.trans hprod)) hcard

/-- Monic coordinate relations over a rational normalization give a uniform
finite-fiber bound for its integer-scaled polynomial map. -/
theorem normalization_fiberBound {h d : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ))
    (g : MvPolynomial (Fin d) ℚ →ₐ[ℚ] CoordinateAlgebra S) (hg : g.IsIntegral)
    (r : Fin d → MvPolynomial (Fin h) ℚ)
    (hr : ∀ j, Ideal.Quotient.mkₐ ℚ (coordinateIdeal S) (r j) = g (X j))
    (c : ℤ) (hc : c ≠ 0) (π : Fin d → MvPolynomial (Fin h) ℤ)
    (hπ : ∀ j, map (Int.castRingHom ℚ) (π j) = C (c : ℚ) * r j) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [CharZero K] [Algebra ℚ K], FiberBound S π B K := by
  classical
  choose q hqm hq using fun i : Fin h =>
    hg (Ideal.Quotient.mkₐ ℚ (coordinateIdeal S) (X i))
  refine ⟨∏ i, (q i).natDegree, ?_⟩
  intro K _ _ _ x hx hsame
  have hπeval (z : Fin h → K) (j : Fin d) :
      eval₂ (Int.castRingHom K) z (π j) = (c : K) * aeval z (r j) := by
    rw [← aeval_int_map z, hπ j, map_mul, aeval_C]
    simp
  have hproj (l : Fin ((∏ i, (q i).natDegree) + 1)) :
      (pointHom (hx l)).comp g = (pointHom (hx 0)).comp g := by
    ext j
    simp only [AlgHom.comp_apply, ← hr j, pointHom_mk]
    apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hc)
    simpa only [hπeval] using hsame l j
  let P : Fin h → Polynomial K := fun i =>
    (q i).map ((pointHom (hx 0)).comp g).toRingHom
  have hP (i : Fin h) : P i ≠ 0 := ((hqm i).map _).ne_zero
  have hroot (l : Fin ((∏ i, (q i).natDegree) + 1)) (i : Fin h) :
      (P i).eval (x l i) = 0 := by
    have hz := congrArg (pointHom (hx l)).toRingHom (hq i)
    rw [Polynomial.hom_eval₂, map_zero] at hz
    change Polynomial.eval₂ (((pointHom (hx l)).comp g).toRingHom)
      (pointHom (hx l) (Ideal.Quotient.mkₐ ℚ (coordinateIdeal S) (X i))) (q i) = 0 at hz
    rw [pointHom_mk, aeval_X, hproj l] at hz
    simpa only [P, Polynomial.eval_map] using hz
  apply not_injective_of_coordinate_roots P hP x hroot
  simp only [P, (hqm _).natDegree_map, Fintype.card_fin]
  exact Nat.lt_succ_self _

/-- The characteristic-zero finite-projection certificate.  This includes the
zero coordinate algebra: its locus is empty and has the fiber bound zero. -/
theorem exists_finite_projection {h D : ℕ} (S : Finset (MvPolynomial (Fin h) ℤ))
    (hbound : ∀ (K : Type) [Field K] [CharZero K] [Algebra ℚ K] (x : Fin h → K),
      Equations S x → Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ D) :
    ∃ (d : ℕ), d ≤ D ∧ ∃ (π : Fin d → MvPolynomial (Fin h) ℤ) (B : ℕ),
      ∀ (K : Type) [Field K] [CharZero K] [Algebra ℚ K], FiberBound S π B K := by
  classical
  by_cases hn : Nontrivial (CoordinateAlgebra S)
  · let := hn
    obtain ⟨d, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg ℚ (CoordinateAlgebra S)
    have hd := normalization_dimension_le S hbound g hginj hgint
    choose r hr using fun j : Fin d =>
      Ideal.Quotient.mkₐ_surjective ℚ (coordinateIdeal S) (g (X j))
    obtain ⟨c, hc, π, hπ⟩ := integer_polynomial_multiple r
    obtain ⟨B, hB⟩ := normalization_fiberBound S g hgint r hr c hc π hπ
    exact ⟨d, hd, π, B, hB⟩
  · have : Subsingleton (CoordinateAlgebra S) := not_nontrivial_iff_subsingleton.mp hn
    refine ⟨0, Nat.zero_le D, Fin.elim0, 0, ?_⟩
    intro K _ _ _ x hx _ _
    have hz := congrArg (pointHom (hx 0)) (Subsingleton.elim (0 : CoordinateAlgebra S) 1)
    exact zero_ne_one (by simpa only [map_zero, map_one] using hz)

end PrimePoint
end Erdos571LowerAudit
