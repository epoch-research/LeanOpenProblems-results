import Mathlib

/-!
# Elementary field-valued point bounds from module generators

If an algebra is spanned as a module by `c` elements, it has at most `c` algebra maps to
any field over the coefficient ring. No free-module assumption, algebraic closure, degree
bound, or finite-field hypothesis is needed. This is the elementary fiber-count input to a
Noether-normalization upper bound and to a fixed-family quasi-finite-fiber bound.
-/

namespace Erdos571.AlgebraicLower

section GeneratorBound

variable {R A L ι : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Field L] [Algebra R L]

/-- Restriction of an `R`-linear map to a family of module generators, linear over the
field in its codomain. -/
def restrictLinearMap (v : ι → A) : (A →ₗ[R] L) →ₗ[L] (ι → L) where
  toFun f i := f (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction to a spanning family is injective, even when the coefficient ring is not
itself a field and the source module is not free. -/
theorem restrictLinearMap_injective (v : ι → A)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Function.Injective (restrictLinearMap (R := R) (L := L) v) := by
  intro f g h
  exact LinearMap.ext_on_range hv (fun i => congrFun h i)

/-- Artin independence survives restriction to a module-spanning family. -/
theorem linearIndependent_algHom_on_generators (v : ι → A)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    LinearIndependent L (fun f : A →ₐ[R] L => fun i => f (v i)) := by
  exact (linearIndependent_algHom_toLinearMap R A L).map'
    (restrictLinearMap (R := R) v) (LinearMap.ker_eq_bot.mpr (restrictLinearMap_injective v hv))

variable [Fintype ι]

/-- A finite spanning family makes the set of field-valued algebra maps finite. -/
theorem finite_algHom_of_span (v : ι → A)
    (hv : Submodule.span R (Set.range v) = ⊤) : Finite (A →ₐ[R] L) :=
  (linearIndependent_algHom_on_generators (L := L) v hv).finite

/-- An algebra spanned by `c` module generators has at most `c` maps to any field over its
coefficient ring. This bounds geometric points as well as finite-field rational points. -/
theorem card_algHom_le_of_span (v : ι → A)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Nat.card (A →ₐ[R] L) ≤ Fintype.card ι := by
  have hi := linearIndependent_algHom_on_generators (L := L) v hv
  let : Finite (A →ₐ[R] L) := hi.finite
  let : Fintype (A →ₐ[R] L) := Fintype.ofFinite _
  simpa [Nat.card_eq_fintype_card] using hi.fintype_card_le_finrank

/-- A finite module admits a single field-independent bound on its field-valued algebra
maps. The bound is a number of module generators, not a degree or a presumed free rank. -/
theorem exists_uniform_algHom_bound (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] [Module.Finite R A] :
    ∃ c : ℕ, ∀ (L : Type*) [Field L] [Algebra R L],
      Finite (A →ₐ[R] L) ∧ Nat.card (A →ₐ[R] L) ≤ c := by
  obtain ⟨c, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := A)
  refine ⟨c, ?_⟩
  intro L _ _
  exact ⟨finite_algHom_of_span (L := L) v hv,
    by simpa using card_algHom_le_of_span (L := L) v hv⟩

end GeneratorBound

section RestrictionFibers

variable {R B A L ι : Type*} [CommRing R] [CommRing B] [Ring A]
  [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
  [Field L] [Algebra R L] [Fintype ι]

/-- Over a fixed field-valued point of a coefficient algebra, the lifts to a finite module
algebra form a finite set bounded by the number of module generators. -/
theorem finite_and_card_restrict_fiber_le (v : ι → A)
    (hv : Submodule.span B (Set.range v) = ⊤) (g : B →ₐ[R] L) :
    Finite {f : A →ₐ[R] L // f.comp (IsScalarTower.toAlgHom R B A) = g} ∧
      Nat.card {f : A →ₐ[R] L // f.comp (IsScalarTower.toAlgHom R B A) = g} ≤
        Fintype.card ι := by
  let : Algebra B L := g.toRingHom.toAlgebra
  let lift : {f : A →ₐ[R] L // f.comp (IsScalarTower.toAlgHom R B A) = g} →
      (A →ₐ[B] L) := fun f =>
    { toRingHom := f.1.toRingHom
      commutes' := fun b => DFunLike.congr_fun f.2 b }
  have hinj : Function.Injective lift := by
    intro f h e
    apply Subtype.ext
    ext a
    exact DFunLike.congr_fun e a
  let : Finite (A →ₐ[B] L) := finite_algHom_of_span v hv
  exact ⟨Finite.of_injective lift hinj,
    (Nat.card_le_card_of_injective lift hinj).trans (card_algHom_le_of_span v hv)⟩

/-- Counting the field-valued points of a finite-module algebra by restricting to the
coefficient algebra. Neither algebra is assumed free as a module. -/
theorem finite_and_card_algHom_le_mul (v : ι → A)
    (hv : Submodule.span B (Set.range v) = ⊤) [Finite (B →ₐ[R] L)] :
    Finite (A →ₐ[R] L) ∧
      Nat.card (A →ₐ[R] L) ≤ Fintype.card ι * Nat.card (B →ₐ[R] L) := by
  classical
  let restrict : (A →ₐ[R] L) → (B →ₐ[R] L) :=
    fun f => f.comp (IsScalarTower.toAlgHom R B A)
  have hfib (g : B →ₐ[R] L) := finite_and_card_restrict_fiber_le v hv g
  let : ∀ g, Finite {f // restrict f = g} := fun g => (hfib g).1
  let : Fintype (B →ₐ[R] L) := Fintype.ofFinite _
  let : Finite (A →ₐ[R] L) := Finite.of_equiv _ (Equiv.sigmaFiberEquiv restrict)
  refine ⟨inferInstance, ?_⟩
  calc
    Nat.card (A →ₐ[R] L) = ∑ g : B →ₐ[R] L, Nat.card {f // restrict f = g} := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv restrict), Nat.card_sigma]
    _ ≤ ∑ _g : B →ₐ[R] L, Fintype.card ι := Finset.sum_le_sum (fun g _ => (hfib g).2)
    _ = Fintype.card ι * Nat.card (B →ₐ[R] L) := by
      simp [Nat.card_eq_fintype_card, mul_comm]

end RestrictionFibers

section PolynomialNormalization

variable {R L σ : Type*} [CommRing R] [Field L] [Algebra R L]

/-- Field-valued maps from a polynomial algebra are exactly assignments to its variables. -/
noncomputable def polynomialAlgHomEquiv : (MvPolynomial σ R →ₐ[R] L) ≃ (σ → L) where
  toFun f i := f (MvPolynomial.X i)
  invFun := MvPolynomial.aeval
  left_inv f := (MvPolynomial.aeval_unique f).symm
  right_inv x := by funext i; exact MvPolynomial.aeval_X x i

/-- A normalization certificate gives an upper point count. If an algebra is spanned by
`c` elements over a polynomial algebra in `e` variables, it has at most `c * q^e` points
over a field of size `q`. There is no Lang–Weil or Bézout hypothesis. -/
theorem finite_and_card_algHom_le_of_polynomial_span
    {A ι : Type*} [Ring A] [Algebra R A] [Algebra (MvPolynomial σ R) A]
    [IsScalarTower R (MvPolynomial σ R) A] [Fintype σ] [Fintype ι] [Fintype L]
    (v : ι → A) (hv : Submodule.span (MvPolynomial σ R) (Set.range v) = ⊤) :
    Finite (A →ₐ[R] L) ∧
      Nat.card (A →ₐ[R] L) ≤ Fintype.card ι * Fintype.card L ^ Fintype.card σ := by
  let : Finite (MvPolynomial σ R →ₐ[R] L) :=
    Finite.of_equiv (σ → L) polynomialAlgHomEquiv.symm
  have hcard : Nat.card (MvPolynomial σ R →ₐ[R] L) =
      Fintype.card L ^ Fintype.card σ := by
    rw [Nat.card_congr polynomialAlgHomEquiv, Nat.card_fun]
    simp [Nat.card_eq_fintype_card]
  simpa only [hcard] using finite_and_card_algHom_le_mul (R := R) (L := L) v hv

end PolynomialNormalization

/-- Noether normalization together with an upper point count for every finite extension
field. The exponent is the number of normalization variables; identifying it with a geometric
dimension is deliberately not part of this theorem. -/
theorem exists_normalization_with_point_bound (k A : Type*) [Field k] [CommRing A]
    [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (e : ℕ) (g : MvPolynomial (Fin e) k →ₐ[k] A),
      Function.Injective g ∧ g.Finite ∧ ∃ c : ℕ,
        ∀ (L : Type*) [Field L] [Algebra k L] [Fintype L],
          Finite (A →ₐ[k] L) ∧ Nat.card (A →ₐ[k] L) ≤ c * Fintype.card L ^ e := by
  obtain ⟨e, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin e) k) A := g.toRingHom.toAlgebra
  let : IsScalarTower k (MvPolynomial (Fin e) k) A :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  let : Module.Finite (MvPolynomial (Fin e) k) A := hgfin
  obtain ⟨c, v, hv⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin e) k) (M := A)
  refine ⟨e, g, hginj, hgfin, c, ?_⟩
  intro L _ _ _
  simpa using finite_and_card_algHom_le_of_polynomial_span (R := k) (L := L) v hv

/-- A fixed finite-type algebra with transcendence degree at most `d` has at most
`c * q^d` field-valued points, for one constant `c` independent of the finite target field.
This uses only Noether normalization and the module-generator point bound, not a rational-point
lower bound. The source algebra need not be a domain or reduced. -/
theorem exists_point_bound_of_trdeg_le (k A : Type*) [Field k] [CommRing A]
    [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] (d : ℕ)
    (hd : Algebra.trdeg k A ≤ d) :
    ∃ c : ℕ, ∀ (L : Type*) [Field L] [Algebra k L] [Fintype L],
      Finite (A →ₐ[k] L) ∧ Nat.card (A →ₐ[k] L) ≤ c * Fintype.card L ^ d := by
  obtain ⟨e, g, hginj, _, c, hc⟩ := exists_normalization_with_point_bound k A
  have he : e ≤ d := by
    have h := (lift_trdeg_le_of_injective g hginj).trans (Cardinal.lift_le.mpr hd)
    simpa [MvPolynomial.trdeg_of_isDomain] using h
  refine ⟨c, ?_⟩
  intro L _ _ _
  exact ⟨(hc L).1, (hc L).2.trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_right Fintype.card_pos he))⟩

section ZeroLocus

variable {k L σ : Type*} [Field k] [Field L] [Algebra k L]

/-- A common zero determines a field-valued point of the quotient coordinate algebra. -/
noncomputable def zeroLocusToAlgHom (I : Ideal (MvPolynomial σ k))
    (x : MvPolynomial.zeroLocus L I) : (MvPolynomial σ k ⧸ I) →ₐ[k] L :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval x.1) x.2

/-- Distinct common zeros give distinct maps of the quotient coordinate algebra. -/
theorem zeroLocusToAlgHom_injective (I : Ideal (MvPolynomial σ k)) :
    Function.Injective (zeroLocusToAlgHom (L := L) I) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hi := DFunLike.congr_fun h (Ideal.Quotient.mk I (MvPolynomial.X i))
  change MvPolynomial.aeval x.1 (MvPolynomial.X i) =
    MvPolynomial.aeval y.1 (MvPolynomial.X i) at hi
  simpa using hi

/-- A finite-dimensional quotient coordinate algebra has finitely many points over
any field extension. No algebraic-closedness hypothesis is required. -/
theorem finite_zeroLocus_of_finite_quotient (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] : Finite (MvPolynomial.zeroLocus L I) :=
  Finite.of_injective _ (zeroLocusToAlgHom_injective (L := L) I)

/-- An elementary zero-dimensional point bound: the number of common zeros is at most
the dimension of the quotient coordinate algebra. A degree-to-dimension estimate is a
separate obligation, not an implicit Bézout assumption. -/
theorem card_zeroLocus_le_finrank_quotient (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    Nat.card (MvPolynomial.zeroLocus L I) ≤ Module.finrank k (MvPolynomial σ k ⧸ I) :=
  (Nat.card_le_card_of_injective _ (zeroLocusToAlgHom_injective (L := L) I)).trans
    (card_algHom_le_finrank k (MvPolynomial σ k ⧸ I) L)

/-- Upper rational-point counting for a fixed affine polynomial ideal, with the exponent
expressed by a transcendence-degree bound on its coordinate algebra. The constant is uniform
over every finite field carrying a `k`-algebra structure. No degree estimate, irreducibility,
reducedness, or Lang–Weil theorem is assumed. -/
theorem exists_zeroLocus_point_bound [Finite σ] (I : Ideal (MvPolynomial σ k))
    (d : ℕ) (hd : Algebra.trdeg k (MvPolynomial σ k ⧸ I) ≤ d) :
    ∃ c : ℕ, ∀ (L : Type*) [Field L] [Algebra k L] [Fintype L],
      Nat.card (MvPolynomial.zeroLocus L I) ≤ c * Fintype.card L ^ d := by
  by_cases hI : I = ⊤
  · subst I
    refine ⟨0, ?_⟩
    intro L _ _ _
    simp [MvPolynomial.zeroLocus_top]
  · let : Nontrivial (MvPolynomial σ k ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    obtain ⟨c, hc⟩ := exists_point_bound_of_trdeg_le k (MvPolynomial σ k ⧸ I) d hd
    refine ⟨c, ?_⟩
    intro L _ _ _
    let : Finite ((MvPolynomial σ k ⧸ I) →ₐ[k] L) := (hc L).1
    exact (Nat.card_le_card_of_injective _ (zeroLocusToAlgHom_injective (L := L) I)).trans
      (hc L).2

end ZeroLocus

end Erdos571.AlgebraicLower
