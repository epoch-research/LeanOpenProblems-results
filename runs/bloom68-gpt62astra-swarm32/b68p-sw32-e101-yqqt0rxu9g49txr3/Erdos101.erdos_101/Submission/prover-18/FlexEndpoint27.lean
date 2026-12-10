import FormalConjecturesUtil

/-!
# Pivot coordinates for the Erdős 101 flex equation

For each derivation `D`, suppose the derivative of each column of `q` is the
sum of a common matrix applied to the column and a scalar times the column.
In coordinates given by a basis of pivot columns `p`, the row term is diagonal:
the derivative of entry `(j,i)` is the entry times `k i - k (p j)`.
Only the row index is required to be finite.
-/

namespace Erdos101.FlexBasis

variable {K R I : Type*} [Field K]

section Pivots

variable [Fintype R] [DecidableEq R]

/-- Express the columns of `q` in the coordinates of the pivot block `q.submatrix id p`. -/
noncomputable def pivotNormalize (q : Matrix R I K) (p : R → I) : Matrix R I K :=
  (q.submatrix id p)⁻¹ * q

/-- The pivot columns in pivot coordinates form the identity matrix. -/
theorem pivotNormalize_pivots (q : Matrix R I K) (p : R → I)
    (hp : (q.submatrix id p).det ≠ 0) : (pivotNormalize q p).submatrix id p = 1 := by
  change (q.submatrix id p)⁻¹ * q.submatrix id p = 1
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp)

end Pivots

variable [CharZero K]

section Flex

variable [Fintype R]

/-- Product rule for a left row operation on a flex. The coefficients of `A`
need not be constant under `D`; their derivatives contribute `A.map D`. -/
theorem derivation_mul_of_flex {S : Type*} (A : Matrix S R K)
    {q : Matrix R I K} {D : Derivation ℚ K K} {B : Matrix R R K} {k : I → K}
    (h : ∀ j i, D (q j i) = (B * q) j i + k i * q j i) (j : S) (i : I) :
    D ((A * q) j i) = ((A.map D + A * B) * q) j i + k i * (A * q) j i := by
  calc
    D ((A * q) j i) = ∑ r, (D (A j r) * q r i + A j r * (B * q) r i +
        k i * (A j r * q r i)) := by
      rw [Matrix.mul_apply, map_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [D.leibniz, h]
      simp only [smul_eq_mul]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.add_mul,
        Matrix.mul_assoc, Matrix.add_apply]
      rfl

variable [DecidableEq R]

/-- On a matrix whose pivot columns are standard, evaluation of the flex
on those columns forces `B` to be diagonal, with diagonal entries `-k (p j)`. -/
theorem derivation_of_standard_pivots (q : Matrix R I K) (p : R → I)
    (hp : q.submatrix id p = 1) {D : Derivation ℚ K K} {B : Matrix R R K} {k : I → K}
    (h : ∀ j i, D (q j i) = (B * q) j i + k i * q j i) (j : R) (i : I) :
    D (q j i) = (k i - k (p j)) * q j i := by
  have hB : B = Matrix.diagonal (fun r ↦ -k (p r)) := by
    ext a r
    have hpiv : q a (p r) = (1 : Matrix R R K) a r := Matrix.ext_iff.mpr hp a r
    have hcol : (B * q) a (p r) = B a r := by
      change (B * q.submatrix id p) a r = _
      rw [hp, Matrix.mul_one]
    have he := h a (p r)
    rw [hpiv, hcol] at he
    by_cases har : a = r
    · subst r
      rw [Matrix.diagonal_apply_eq]
      exact eq_neg_of_add_eq_zero_left (by simpa using he.symm)
    · simpa [har] using he.symm
  rw [h, hB, Matrix.diagonal_mul]
  ring

/-- For a single derivation the *same* column weights `k` work in pivot
coordinates; the new row weight is explicitly `-k (p j)`. -/
theorem derivation_pivotNormalize (q : Matrix R I K) (p : R → I)
    (hp : (q.submatrix id p).det ≠ 0) {D : Derivation ℚ K K} {B : Matrix R R K} {k : I → K}
    (h : ∀ j i, D (q j i) = (B * q) j i + k i * q j i) (j : R) (i : I) :
    D (pivotNormalize q p j i) = (k i - k (p j)) * pivotNormalize q p j i := by
  let P := q.submatrix id p
  have hPq : P * pivotNormalize q p = q :=
    Matrix.mul_nonsing_inv_cancel_left P q (isUnit_iff_ne_zero.mpr hp)
  -- Write the product-rule term as a matrix times the normalized columns, using q = P q'.
  let C := P⁻¹.map D + P⁻¹ * B
  refine derivation_of_standard_pivots _ p (pivotNormalize_pivots q p hp)
    (B := C * P) (k := k) ?_ j i
  intro a t
  rw [Matrix.mul_assoc, hPq]
  exact derivation_mul_of_flex P⁻¹ h a t

/-- A single change of coordinates works for all derivations, giving standard
pivot columns and an additive row/column weight for each derivation. -/
theorem pivotNormalize_flex (q : Matrix R I K) (p : R → I)
    (hp : (q.submatrix id p).det ≠ 0)
    (h : ∀ D : Derivation ℚ K K, ∃ (B : Matrix R R K) (k : I → K),
      ∀ j i, D (q j i) = (B * q) j i + k i * q j i) :
    (pivotNormalize q p).submatrix id p = 1 ∧
      ∀ D : Derivation ℚ K K, ∃ (l : R → K) (k : I → K), ∀ j i,
        D (pivotNormalize q p j i) = (l j + k i) * pivotNormalize q p j i := by
  refine ⟨pivotNormalize_pivots q p hp, ?_⟩
  intro D
  obtain ⟨B, k, hk⟩ := h D
  refine ⟨fun j ↦ -k (p j), k, fun j i ↦ ?_⟩
  simpa only [sub_eq_add_neg, add_comm (k i)] using derivation_pivotNormalize q p hp hk j i

end Flex

/-- Scaling rows by `a` and columns by `b` adds their logarithmic derivatives
to the respective weights. The formula even holds for zero scaling factors. -/
theorem derivation_rescale {q : Matrix R I K} {D : Derivation ℚ K K} {l : R → K} {k : I → K}
    (h : ∀ j i, D (q j i) = (l j + k i) * q j i)
    (a : R → K) (b : I → K) (j : R) (i : I) :
    D (a j * b i * q j i) =
      ((l j + D (a j) / a j) + (k i + D (b i) / b i)) * (a j * b i * q j i) := by
  by_cases ha : a j = 0
  · simp [ha]
  by_cases hb : b i = 0
  · simp [hb]
  simp only [Derivation.leibniz, smul_eq_mul, h]
  field_simp
  ring

end Erdos101.FlexBasis

/-
# Simultaneous normalization on the support of a matrix

For each derivation, suppose the weights of the entries split into a row weight
and a column weight. Nonzero entries then transport weights between the vertices
of the bipartite support graph. Choosing a base vertex in each component gives a
single rescaling that makes all entries constant for all derivations.
-/

namespace Erdos101.FlexGauge

variable {K R I : Type*} [Field K] [CharZero K]

/-- Multiply edge factors along a path, using their inverses when going backwards.
The resulting nonzero factor works for every derivation simultaneously. -/
private theorem exists_path_factor {V : Type*} {E : V → V → Prop}
    (δ : Derivation ℚ K K → V → K)
    (edge : ∀ x y, E x y → ∃ t : K, t ≠ 0 ∧ ∀ D : Derivation ℚ K K,
      D t = (δ D y - δ D x) * t)
    {x y : V} (p : Relation.EqvGen E x y) :
    ∃ t : K, t ≠ 0 ∧ ∀ D : Derivation ℚ K K, D t = (δ D y - δ D x) * t := by
  induction p with
  | rel x y e => exact edge x y e
  | refl x => exact ⟨1, one_ne_zero, by simp⟩
  | symm x y _ ih =>
    obtain ⟨t, ht, hDt⟩ := ih
    refine ⟨t⁻¹, inv_ne_zero ht, fun D ↦ ?_⟩
    rw [D.leibniz_inv, smul_eq_mul, hDt]
    field_simp
    ring
  | trans x y z _ _ hxy hyz =>
    obtain ⟨s, hs, hDs⟩ := hxy
    obtain ⟨t, ht, hDt⟩ := hyz
    refine ⟨s * t, mul_ne_zero hs ht, fun D ↦ ?_⟩
    rw [D.leibniz, hDs, hDt]
    simp only [smul_eq_mul]
    ring

/-- Simultaneously rescale the rows and columns by nonzero scalars so that every
entry is killed by every rational derivation. Neither index type need be finite,
and no connectivity or nonvanishing assumption on the matrix is needed. -/
theorem exists_rescale_constant (q : Matrix R I K)
    (hq : ∀ D : Derivation ℚ K K, ∃ (l : R → K) (k : I → K),
      ∀ j i, D (q j i) = (l j + k i) * q j i) :
    ∃ (a : R → K) (b : I → K), (∀ j, a j ≠ 0) ∧ (∀ i, b i ≠ 0) ∧
      ∀ (D : Derivation ℚ K K) (j : R) (i : I), D (a j * b i * q j i) = 0 := by
  classical
  choose l k hD using hq
  let δ (D : Derivation ℚ K K) : R ⊕ I → K := Sum.elim (fun j ↦ -l D j) (k D)
  let E (x y : R ⊕ I) : Prop := ∃ j i, x = .inl j ∧ y = .inr i ∧ q j i ≠ 0
  have edge (x y : R ⊕ I) (e : E x y) : ∃ t : K, t ≠ 0 ∧ ∀ D : Derivation ℚ K K,
      D t = (δ D y - δ D x) * t := by
    obtain ⟨j, i, rfl, rfl, hji⟩ := e
    refine ⟨q j i, hji, fun D ↦ ?_⟩
    change D (q j i) = (k D i - -l D j) * q j i
    rw [hD, sub_neg_eq_add, add_comm (k D i)]
  let rep (x : R ⊕ I) := (Quot.mk E x).out
  have path (x : R ⊕ I) : Relation.EqvGen E (rep x) x :=
    Quot.eqvGen_exact (Quot.out_eq (Quot.mk E x))
  -- Use paths *from* the representative for rows, and *to* it for columns.
  have row (j : R) := exists_path_factor δ edge (path (.inl j))
  have col (i : I) := exists_path_factor δ edge (.symm _ _ (path (.inr i)))
  choose a ha Da using row
  choose b hb Db using col
  refine ⟨a, b, ha, hb, ?_⟩
  intro D j i
  by_cases hz : q j i = 0
  · simp [hz]
  have e : E (.inl j) (.inr i) := ⟨j, i, rfl, rfl, hz⟩
  have hr : rep (.inl j) = rep (.inr i) := congrArg Quot.out (Quot.sound e)
  rw [D.leibniz, D.leibniz, hD, Da, Db, hr]
  simp only [smul_eq_mul, δ, Sum.elim_inl, Sum.elim_inr]
  ring

end Erdos101.FlexGauge

/-
# Algebraic constants detected by derivations

In characteristic zero, every transcendental element of a field extension is sent to 1 by
some derivation of the field. We extend a single partial derivative on a polynomial subalgebra
using the base change theorem for differentials across a formally étale algebra.
-/

namespace Erdos101.DerivCriterion

open KaehlerDifferential
open scoped TensorProduct

section Etale

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]

/-- Extension of a derivation along a formally étale algebra, with values in that algebra. -/
noncomputable def etaleExtension (d : Derivation R S S) : Derivation R T T :=
  let h : Ω[S⁄R] →ₗ[S] T := (Algebra.linearMap S T).comp d.liftKaehlerDifferential
  ((h.liftBaseChange T).comp (tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap).compDer
    (KaehlerDifferential.D R T)

lemma etaleExtension_algebraMap (d : Derivation R S S) (x : S) :
    etaleExtension d (algebraMap S T x) = algebraMap S T (d x) := by
  change LinearMap.liftBaseChange T ((Algebra.linearMap S T).comp d.liftKaehlerDifferential)
    ((tensorKaehlerEquivOfFormallyEtale R S T).symm (D R T (algebraMap S T x))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
  rfl

end Etale

section Transport

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

/-- Conjugation of a derivation by an algebra isomorphism. -/
def conjugate (e : S ≃ₐ[R] T) (d : Derivation R S S) : Derivation R T T :=
  Derivation.mk' (e.toLinearMap.comp ((d : S →ₗ[R] S).comp e.symm.toLinearMap)) (by
    intro a b
    change e (d (e.symm (a*b))) = a * e (d (e.symm b)) + b * e (d (e.symm a))
    rw [map_mul, Derivation.leibniz]
    simp)

@[simp] lemma conjugate_apply (e : S ≃ₐ[R] T) (d : Derivation R S S) (x : S) :
    conjugate e d (e x) = e (d x) := by
  change e (d (e.symm (e x))) = _
  simp

end Transport

variable {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Prescribe the derivative of one member of a transcendence basis. -/
lemma exists_derivation_basis {ι : Type*} {v : ι → K} (hv : IsTranscendenceBasis F v) (i : ι) :
    ∃ D : Derivation F K K, D (v i) = 1 := by
  let A := Algebra.adjoin F (Set.range v)
  let E := IntermediateField.adjoin F (Set.range v)
  have : Algebra.IsAlgebraic E K := hv.isAlgebraic_field
  have : Algebra.FormallyEtale A E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale A K := Algebra.FormallyEtale.comp A E K
  let d : Derivation F A A := conjugate hv.1.aevalEquiv (MvPolynomial.pderiv i)
  use etaleExtension d
  have hi : algebraMap A K (hv.1.aevalEquiv (MvPolynomial.X i)) = v i := by
    rw [hv.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  rw [← hi, etaleExtension_algebraMap]
  simp [d]

/-- Each transcendental element is distinguished from constants by a self-valued derivation. -/
lemma exists_derivation_of_transcendental {x : K} (hx : Transcendental F x) :
    ∃ D : Derivation F K K, D x = 1 := by
  have hsing : AlgebraicIndepOn F id {x} := by
    exact (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set K))).mpr hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hsing
  exact exists_derivation_basis ht ⟨x, hxt rfl⟩

/-- For an arbitrary characteristic zero base field, the simultaneous constants of all field
    derivations are precisely the elements algebraic over the base. -/
theorem isAlgebraic_iff_forall_derivation_zero {x : K} :
    IsAlgebraic F x ↔ ∀ D : Derivation F K K, D x = 0 := by
  constructor
  · intro h D
    have hsep := (minpoly.irreducible h.isIntegral).separable
    have hnx := hsep.aeval_derivative_ne_zero (minpoly.aeval F x)
    have hh := D.map_aeval (minpoly F x) x
    rw [minpoly.aeval, map_zero, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hnx
  · intro h
    by_contra hx
    obtain ⟨D, hD⟩ := exists_derivation_of_transcendental hx
    exact zero_ne_one ((h D).symm.trans hD)

end Erdos101.DerivCriterion

/-
# Algebraic constants in a finitely generated field extension

If `K/F` is finitely generated as a field, its algebraic constants form a finite
extension of `F`. In particular, for `F = ℚ` they form a single number field in `K`.
-/

namespace FiniteConst27

open scoped TensorProduct

section

attribute [local instance] MvPolynomial.algebraMvPolynomial FractionRing.liftAlgebra

/-- An algebraic extension `C/F` is linearly disjoint from a purely transcendental
extension generated inside the same ambient field `K`. -/
private theorem linearDisjoint_adjoin {F C K ι : Type*} [Field F] [Field C] [Field K]
    [Algebra F C] [Algebra F K] [Algebra C K] [IsScalarTower F C K]
    [Algebra.IsAlgebraic F C] {x : ι → K} (hx : AlgebraicIndependent F x) :
    (IntermediateField.adjoin F (Set.range x)).LinearDisjoint C := by
  -- F(X) ⊗[F] C ≃ C(X), hence the tensor product is itself a field.
  have h : IsField (FractionRing (MvPolynomial ι F) ⊗[F] C) :=
    (Algebra.IsPushout.equiv F (FractionRing (MvPolynomial ι F)) C
      (FractionRing (MvPolynomial ι C))).toMulEquiv.isField (Field.toIsField _)
  apply IntermediateField.LinearDisjoint.of_isField
  exact (Algebra.TensorProduct.congr hx.aevalEquivField.symm
    (AlgEquiv.refl : C ≃ₐ[F] C)).toMulEquiv.isField h

end

/-- In a tower `K/C/F`, if `K/F` is finitely generated as a field and `C/F`
is algebraic, then `C/F` is finite. -/
theorem finiteDimensional_of_algebraic_tower (F C K : Type*) [Field F] [Field C] [Field K]
    [Algebra F C] [Algebra F K] [Algebra C K] [IsScalarTower F C K]
    [Algebra.IsAlgebraic F C] [Algebra.EssFiniteType F K] : FiniteDimensional F C := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  let T := IntermediateField.adjoin F (Set.range ((↑) : s → K))
  have : Algebra.IsAlgebraic T K := hs.isAlgebraic_field
  have : Algebra.EssFiniteType T K := Algebra.EssFiniteType.of_comp F T K
  have : FiniteDimensional T K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  -- A basis of C/F stays independent over T = F(s), where K has finite dimension.
  have h : T.LinearDisjoint C := linearDisjoint_adjoin hs.1
  let b := Module.Basis.ofVectorSpace F C
  have := (h.linearIndependent_right' b.linearIndependent).finite
  exact Module.Finite.of_basis b

/-- The relative algebraic closure in a finitely generated field extension is finite-dimensional. -/
theorem finiteDimensional_algebraicClosure (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Algebra.EssFiniteType F K] : FiniteDimensional F (algebraicClosure F K) :=
  finiteDimensional_of_algebraic_tower F (algebraicClosure F K) K

/-- Version using an explicit finite-generation hypothesis on the top intermediate field. -/
theorem finiteDimensional_algebraicClosure_of_fg {F K : Type*} [Field F] [Field K] [Algebra F K]
    (h : (⊤ : IntermediateField F K).FG) : FiniteDimensional F (algebraicClosure F K) := by
  have := IntermediateField.fg_top_iff.mp h
  exact finiteDimensional_algebraicClosure F K

/-- The algebraic constants in a finitely generated extension of `ℚ` form a number field. -/
theorem numberField_algebraicClosure (K : Type*) [Field K] [Algebra ℚ K]
    [Algebra.EssFiniteType ℚ K] : NumberField (algebraicClosure ℚ K) := by
  -- Use the rational algebra structure inherited from the given extension.
  let := (algebraicClosure ℚ K).algebra' (R' := ℚ)
  have := finiteDimensional_algebraicClosure ℚ K
  exact NumberField.of_module_finite ℚ _

/-- One number field inside `K` contains exactly the elements algebraic over `ℚ`. -/
theorem exists_numberField (K : Type*) [Field K] [Algebra ℚ K] [Algebra.EssFiniteType ℚ K] :
    ∃ C : IntermediateField ℚ K, NumberField C ∧ ∀ x : K, x ∈ C ↔ IsAlgebraic ℚ x :=
  ⟨algebraicClosure ℚ K, numberField_algebraicClosure K, fun _ ↦ mem_algebraicClosure_iff⟩

end FiniteConst27

namespace Erdos101.FlexEndpoint

variable {K R I : Type*} [Field K] [CharZero K] [Fintype R] [DecidableEq R]

/-- A single projective change of coordinates puts all columns over the algebraic numbers.
It suffices that *for every derivation* the velocities of all columns are simultaneously
projective-linear, up to independent column scalings. No finiteness assumption on `I` or `K`. -/
theorem exists_algebraic_projective_chart (q : Matrix R I K) (p : R → I)
    (hp : (q.submatrix id p).det ≠ 0)
    (hflex : ∀ D : Derivation ℚ K K, ∃ (B : Matrix R R K) (k : I → K),
      ∀ j i, D (q j i) = (B * q) j i + k i * q j i) :
    ∃ (A : Matrix R R K) (b : I → K), IsUnit A ∧ (∀ i, b i ≠ 0) ∧
      ∀ j i, IsAlgebraic ℚ (b i * (A * q) j i) := by
  let P := q.submatrix id p
  obtain ⟨a, b, ha, hb, hc⟩ := FlexGauge.exists_rescale_constant _
    (FlexBasis.pivotNormalize_flex q p hp hflex).2
  refine ⟨Matrix.diagonal a * P⁻¹, b, ?_, hb, ?_⟩
  · apply IsUnit.mul
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ ha j)
    · apply Matrix.isUnit_nonsing_inv_iff.mpr
      exact (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hp)
  · intro j i
    rw [Matrix.mul_assoc, Matrix.diagonal_mul]
    change IsAlgebraic ℚ (b i * (a j * FlexBasis.pivotNormalize q p j i))
    rw [← mul_assoc, mul_comm (b i) (a j), DerivCriterion.isAlgebraic_iff_forall_derivation_zero]
    exact fun D ↦ hc D j i

/-- Over a finitely generated realization field a single projective change places these
possibly infinitely many columns in one and the same number field. -/
theorem exists_numberField_projective_chart [Algebra.EssFiniteType ℚ K]
    (q : Matrix R I K) (p : R → I) (hp : (q.submatrix id p).det ≠ 0)
    (hflex : ∀ D : Derivation ℚ K K, ∃ (B : Matrix R R K) (k : I → K),
      ∀ j i, D (q j i) = (B * q) j i + k i * q j i) :
    ∃ (C : IntermediateField ℚ K) (A : Matrix R R K) (b : I → K), NumberField C ∧
      IsUnit A ∧ (∀ i, b i ≠ 0) ∧ ∀ j i, b i * (A * q) j i ∈ C := by
  obtain ⟨A, b, hA, hb, hc⟩ := exists_algebraic_projective_chart q p hp hflex
  obtain ⟨C, hC, hCmem⟩ := FiniteConst27.exists_numberField K
  exact ⟨C, A, b, hC, hA, hb, fun j i ↦ (hCmem _).mpr (hc j i)⟩

end Erdos101.FlexEndpoint
