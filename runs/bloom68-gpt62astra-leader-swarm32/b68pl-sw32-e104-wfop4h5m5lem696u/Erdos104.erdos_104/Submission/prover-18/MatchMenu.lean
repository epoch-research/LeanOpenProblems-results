import FormalConjecturesUtil

/-! # A finite menu for matched specializations

Let `A` and `B` be two field extensions of `F`. If, in every common field,
an element of `A` is identified with some member of a list in `B`, its minimal
polynomial over `F` divides the split polynomial of the entire list. -/

open Polynomial
open scoped TensorProduct

noncomputable section

namespace Erdos104.MatchMenu

universe u

variable {F A B : Type u} [Field F] [Field A] [Field B]
variable [Algebra F A] [Algebra F B]

/-- All matched embeddings into common superfields. The right operand in the
base-change tensor is `A`, so the polynomial coefficients are in `B`. -/
def Hits (a : A) {n : ℕ} (v : Fin n → B) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra F L] (f : A →ₐ[F] L) (g : B →ₐ[F] L),
    ∃ i, f a = g (v i)

abbrev inc : A →ₐ[F] B ⊗[F] A := Algebra.TensorProduct.includeRight

private theorem minpoly_inc (a : A) (ha : IsIntegral F a) :
    minpoly B (inc (F := F) (B := B) a) = (minpoly F a).map (algebraMap F B) := by
  refine minpoly.eq_of_linearIndependent _ _ ((minpoly.monic ha).map _) ?_ (minpoly F a).natDegree ?_ ?_
  · rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  · rw [degree_map, degree_eq_natDegree (minpoly.ne_zero ha)]
  · have hh := Module.Flat.linearIndependent_one_tmul (S := B) (linearIndependent_pow (K := F) a)
    simpa only [inc, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_pow, one_pow] using hh

private theorem transcendental_inc {a : A} (ha : Transcendental F a) :
    Transcendental B (inc (F := F) (B := B) a) := by
  have h : LinearIndependent F (fun i : ℕ ↦ a ^ i) := by
    have := (basisMonomials F).linearIndependent.map' (aeval a).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ha))
    simpa [Function.comp_def, coe_basisMonomials, aeval_monomial] using this
  have hh : LinearIndependent B (fun i : ℕ ↦ inc (F := F) (B := B) a ^ i) := by
    simpa only [inc, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_pow, one_pow] using Module.Flat.linearIndependent_one_tmul (S := B) h
  intro ⟨p,hp,h0⟩
  rw [aeval_eq_sum_range] at h0
  exact hp (Polynomial.leadingCoeff_eq_zero.mp (linearIndependent_iff'.mp hh _ _ h0 _
    (Finset.mem_range.mpr (Nat.lt_succ_self _))))

private def menuPolynomial {n : ℕ} (v : Fin n → B) : B[X] := ∏ i, (X - C (v i))

private theorem nilpotent_evaluation {a : A} {n : ℕ} {v : Fin n → B} (h : Hits (F := F) a v) :
    IsNilpotent (aeval (inc (F := F) (B := B) a) (menuPolynomial v)) := by
  classical
  let R := B ⊗[F] A
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  let _ : J.IsPrime := hJ
  let L := FractionRing (R ⧸ J)
  let f : R →ₐ[F] L := (IsScalarTower.toAlgHom F (R ⧸ J) L).comp (Ideal.Quotient.mkₐ F J)
  obtain ⟨i, hi⟩ := h L (f.comp inc) (f.comp Algebra.TensorProduct.includeLeft)
  have h0 : f (inc a - (algebraMap B R) (v i)) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hi
  have hmem : inc (F := F) (B := B) a - algebraMap B R (v i) ∈ J := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply (IsFractionRing.injective (R ⧸ J) L)
    rw [map_zero]
    exact h0
  simpa [menuPolynomial, R] using Ideal.prod_mem J (f := fun j ↦ inc a - algebraMap B R (v j)) (Finset.mem_univ i) hmem

/-- A bounded special-value set at all matched embeddings detects algebraicity
and controls the exact separable degree. -/
theorem minpoly_dvd_list [CharZero F] {a : A} {n : ℕ} {v : Fin n → B} (h : Hits (F := F) a v) :
    IsIntegral F a ∧
      (minpoly F a).map (algebraMap F B) ∣ ∏ i, (X - C (v i)) := by
  obtain ⟨m, hm⟩ := nilpotent_evaluation h
  have hP : (menuPolynomial v).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have h0 : aeval (inc (F := F) (B := B) a) ((menuPolynomial v)^m) = 0 := by simpa using hm
  have hi : IsIntegral F a := by
    by_contra hn
    exact transcendental_inc (B := B) (mt isAlgebraic_iff_isIntegral.mp hn)
      ⟨(menuPolynomial v)^m, (hP.pow m).ne_zero, h0⟩
  refine ⟨hi, ?_⟩
  have hd := minpoly.dvd B (inc a) h0
  rw [minpoly_inc a hi] at hd
  exact (Polynomial.Separable.squarefree ((Irreducible.separable (minpoly.irreducible hi)).map)).isRadical _ _ hd


/-- Degree bound and a genuine list member on the same irreducible equation. -/
theorem minpoly_on_menu [CharZero F] {a : A} {n : ℕ} {v : Fin n → B} (h : Hits (F := F) a v) :
    IsIntegral F a ∧ (minpoly F a).natDegree ≤ n ∧ ∃ i, aeval (v i) (minpoly F a) = 0 := by
  classical
  obtain ⟨hi,hd⟩ := minpoly_dvd_list h
  have hP : (menuPolynomial v).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg := natDegree_le_of_dvd hd hP.ne_zero
  rw [(minpoly.monic hi).natDegree_map, natDegree_prod_of_monic _ (fun i ↦ X - C (v i)) (fun i _ ↦ monic_X_sub_C _)] at hdeg
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hdeg
  refine ⟨hi,hdeg,?_⟩
  let R := B ⊗[F] A
  obtain ⟨J,hJ⟩ := Ideal.exists_maximal R
  let _ : J.IsMaximal := hJ
  let _ : Field (R ⧸ J) := Ideal.Quotient.field J
  let f : A →ₐ[F] (R ⧸ J) := (Ideal.Quotient.mkₐ F J).comp inc
  let g : B →ₐ[F] (R ⧸ J) := (Ideal.Quotient.mkₐ F J).comp Algebra.TensorProduct.includeLeft
  obtain ⟨i,hfg⟩ := h (R ⧸ J) f g
  refine ⟨i,g.injective ?_⟩
  change g (aeval (v i) (minpoly F a)) = g 0
  rw [map_zero, ← aeval_algHom_apply g, ← hfg, aeval_algHom_apply f, minpoly.aeval, map_zero]

open scoped nonZeroDivisors

private theorem primitive_irred {R S : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [Field S] [Algebra R S] [IsFractionRing R S] {p : S[X]} (hp : Irreducible p) :
    Irreducible (IsLocalization.integerNormalization R⁰ p).primPart := by
  let Q := IsLocalization.integerNormalization R⁰ p
  have hQ : Q ≠ 0 := IsFractionRing.integerNormalization_eq_zero_iff.not.mpr hp.ne_zero
  let f := algebraMap R S
  have inj : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨r,hr,hrQ : Q.map f = r • p⟩ := IsLocalization.integerNormalization_spec R⁰ p
  have hr' : (f r) ≠ 0 := inj.ne_iff' (map_zero f) |>.mpr (nonZeroDivisors.ne_zero hr)
  have hcont : f Q.content ≠ 0 := inj.ne_iff' (map_zero f) |>.mpr (content_eq_zero_iff.not.mpr hQ)
  have hrm : Q.map f = C (f r) * p := by simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using hrQ
  have hcm : Q.map f = C (f Q.content) * Q.primPart.map f := by
    conv_lhs => rw [Q.eq_C_content_mul_primPart]
    simp
  have A1 : Associated (Q.map f) p := hrm ▸ associated_unit_mul_left _ _ (isUnit_C.mpr hr'.isUnit)
  have A2 : Associated (Q.map f) (Q.primPart.map f) := hcm ▸ associated_unit_mul_left _ _ (isUnit_C.mpr hcont.isUnit)
  exact (IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := S) (isPrimitive_primPart Q)).mpr
    ((A1.symm.trans A2).irreducible hp)

/-- Matched embeddings over a rational abscissa field produce an actual irreducible
plane polynomial over the field of constants, applying simultaneously to both sides. -/
theorem plane_carrier {k : Type u} [Field k] [CharZero k]
    [Algebra (RatFunc k) A] [Algebra (RatFunc k) B] {a : A} {n : ℕ} {v : Fin n → B}
    (h : Hits (F := RatFunc k) a v) :
    ∃ P : k[X][X], Irreducible P ∧ P.natDegree ≤ n ∧
      P.eval₂ ((algebraMap (RatFunc k) A).comp (algebraMap k[X] (RatFunc k))) a = 0 ∧
      ∃ i, P.eval₂ ((algebraMap (RatFunc k) B).comp (algebraMap k[X] (RatFunc k))) (v i) = 0 := by
  classical
  obtain ⟨hi, hdeg, i, hv⟩ := minpoly_on_menu h
  let p := minpoly (RatFunc k) a
  let R := k[X]
  let Q := IsLocalization.integerNormalization (nonZeroDivisors R) p
  have hQ : Q ≠ 0 := IsFractionRing.integerNormalization_eq_zero_iff.not.mpr (minpoly.ne_zero hi)
  obtain ⟨r,_, hr : Q.map _ = r • p⟩ := IsLocalization.integerNormalization_spec R⁰ p
  have inj := IsFractionRing.injective R (RatFunc k)
  have hj (L : Type u) [Field L] [Algebra (RatFunc k) L] : Function.Injective ((algebraMap (RatFunc k) L).comp (algebraMap R (RatFunc k))) :=
    (algebraMap (RatFunc k) L).injective.comp inj
  refine ⟨Q.primPart, primitive_irred (minpoly.irreducible hi), ?_, ?_, i, ?_⟩
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective inj, hr]
    exact (natDegree_smul_le _ _).trans hdeg
  · apply eval₂_primPart_eq_zero (hj A) hQ
    exact IsLocalization.integerNormalization_eval₂_eq_zero R⁰ _ p (minpoly.aeval _ a)
  · apply eval₂_primPart_eq_zero (hj B) hQ
    exact IsLocalization.integerNormalization_eval₂_eq_zero R⁰ _ p hv

end Erdos104.MatchMenu
