import Submission.Proof.NonstationaryRoot

/-! # A real place with zero kernel on a finitely generated field of real germs

Use a finite transcendence basis, then one primitive element for the remaining
finite separable extension. Work with a polynomial over the parameter ring,
not an evaluation homomorphism on the whole rational function field at an
ordinary frame (such a homomorphism need not exist). Only after perturbing do
we identify the two rational function fields and lift the primitive root.
-/

namespace Audit104.Nonstationary
noncomputable section
open Polynomial IntermediateField

private def basisEquiv {k F ι : Type*} [Field k] [Field F] [Algebra k F] {t : ι → F}
    (ht : AlgebraicIndependent k t) : FractionRing (MvPolynomial ι k) ≃+* adjoin k (Set.range t) :=
  ht.aevalEquivField.toRingEquiv

variable {ι K : Type*} [Field K] [Algebra ℚ K] {t : ι → K}

/-- The canonical inclusion of parameter polynomials in the basis field. -/
def basisHom (ht : AlgebraicIndependent ℚ t) :
    MvPolynomial ι ℚ →+* adjoin ℚ (Set.range t) :=
  (basisEquiv ht).toRingHom.comp (algebraMap _ (FractionRing (MvPolynomial ι ℚ)))

theorem coe_basisHom (ht : AlgebraicIndependent ℚ t) (p : MvPolynomial ι ℚ) :
    ((basisHom ht p : adjoin ℚ (Set.range t)) : K) = MvPolynomial.aeval t p :=
  ht.aevalEquivField_algebraMap_apply_coe p

private theorem clear_minpoly (ht : AlgebraicIndependent ℚ t) (p : (adjoin ℚ (Set.range t))[X]) :
    ∃ (Q : (MvPolynomial ι ℚ)[X]) (d : adjoin ℚ (Set.range t)),
      d ≠ 0 ∧ Q.map (basisHom ht) = C d * p := by
  let R := MvPolynomial ι ℚ
  let F := FractionRing R
  let e := basisEquiv ht
  let q := p.map e.symm.toRingHom
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
  let Q := IsLocalization.integerNormalization (nonZeroDivisors R) q
  have hb' : algebraMap R F b ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hb
    ((IsFractionRing.injective R F) (h.trans (map_zero _).symm))
  refine ⟨Q, e (algebraMap R F b), (_root_.map_ne_zero _).mpr hb', ?_⟩
  have hinv : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
    RingHom.ext fun a ↦ e.apply_symm_apply a
  rw [← algebraMap_smul F, Polynomial.smul_eq_C_mul] at he
  change Q.map (e.toRingHom.comp (algebraMap R F)) = _
  rw [← Polynomial.map_map, show Q.map (algebraMap R F) = _ from he, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_map, hinv, Polynomial.map_id]
  rfl

private theorem specialize_clear {B A : Type*} [Field B] [Field A] [Algebra ℚ A]
    (Q : (MvPolynomial ι ℚ)[X]) (p : B[X]) (g : MvPolynomial ι ℚ →+* B) (d : B)
    (hQ : Q.map g = C d * p) (f : B →+* A) (u : ι → A)
    (hf : f.comp g = (MvPolynomial.aeval u).toRingHom) (x : A) :
    specialize Q u x = f d * p.eval₂ f x := by
  rw [specialize, ← hf, ← eval₂_map, hQ, eval₂_mul, eval₂_C]

private theorem lift_powerBasis [Fintype ι] (ht : AlgebraicIndependent ℚ t)
    (pb : PowerBasis (adjoin ℚ (Set.range t)) K)
    (hs : IsSeparable (adjoin ℚ (Set.range t)) pb.gen) (j : K →ₐ[ℚ] RealGerm) :
    Nonempty (K →ₐ[ℚ] ℝ) := by
  let B := adjoin ℚ (Set.range t)
  let p := minpoly B pb.gen
  obtain ⟨Q,d,hd,hQ⟩ := clear_minpoly ht p
  have hQ' : Q.derivative.map (basisHom ht) = C d * p.derivative := by
    rw [← derivative_map, hQ, derivative_C_mul]
  let f := j.toRingHom.comp (algebraMap B K)
  let v i := j (t i)
  have hf : f.comp (basisHom ht) = (MvPolynomial.aeval v).toRingHom := by
    apply RingHom.ext; intro a
    change j (((basisHom ht a : B) : K)) = _
    rw [coe_basisHom]; exact MvPolynomial.comp_aeval_apply t j a
  have eval (r : B[X]) : r.eval₂ f (j pb.gen) = j (aeval pb.gen r) :=
    (r.hom_eval₂ (algebraMap B K) j.toRingHom pb.gen).symm
  have he := specialize_clear Q p _ _ hQ f v hf (j pb.gen)
  rw [eval, minpoly.aeval, map_zero, mul_zero] at he
  have hn : specialize Q.derivative v (j pb.gen) ≠ 0 := by
    rw [specialize_clear _ _ _ _ hQ' f v hf, eval]
    exact mul_ne_zero ((_root_.map_ne_zero f).mpr hd)
      ((_root_.map_ne_zero j).mpr (hs.aeval_derivative_ne_zero (minpoly.aeval B pb.gen)))
  obtain ⟨u,y,hu,hy⟩ := specialize_simple_root Q v (j pb.gen) he hn
  let f' : B →+* ℝ := (algebraMap (adjoin ℚ (Set.range u)) ℝ).comp
    ((basisEquiv ht).symm.trans (basisEquiv hu)).toRingHom
  have hf' : f'.comp (basisHom ht) = (MvPolynomial.aeval u).toRingHom := by
    apply RingHom.ext; intro a
    change (((basisEquiv hu) ((basisEquiv ht).symm ((basisEquiv ht) _))) : ℝ) = _
    rw [RingEquiv.symm_apply_apply]; exact hu.aevalEquivField_algebraMap_apply_coe a
  rw [specialize_clear _ _ _ _ hQ f' u hf'] at hy
  let : Algebra B ℝ := f'.toAlgebra
  exact ⟨(pb.lift y ((mul_eq_zero.mp hy).resolve_left
    ((_root_.map_ne_zero f').mpr hd))).toRingHom.toRatAlgHom⟩

/-- Every finitely generated rational field admitting a field embedding in the
real sequence germs admits a field embedding in ordinary `ℝ`. No order or
real-constant preservation is asserted. -/
theorem exists_real_hom (K : Type*) [Field K] [Algebra ℚ K] [Algebra.EssFiniteType ℚ K]
    (j : K →ₐ[ℚ] RealGerm) : Nonempty (K →ₐ[ℚ] ℝ) := by
  classical
  obtain ⟨s,hs⟩ := exists_finset_isTranscendenceBasis ℚ K
  let B := adjoin ℚ (Set.range ((↑) : s → K))
  have : Algebra.IsAlgebraic B K := hs.isAlgebraic_field
  have : Algebra.EssFiniteType B K := .of_comp ℚ B K
  have : FiniteDimensional B K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let pb := Field.powerBasisOfFiniteOfSeparable B K
  exact lift_powerBasis hs.1 pb (Algebra.IsSeparable.isSeparable B pb.gen) j

/-- In particular the source can be *the actual intermediate field*, not an
unrelated abstract model of the incidence equations. -/
theorem exists_real_hom_adjoin {s : Set RealGerm} (hs : s.Finite) :
    Nonempty (adjoin ℚ s →ₐ[ℚ] ℝ) := by
  classical
  have : Algebra.EssFiniteType ℚ (adjoin ℚ s) := essFiniteType_iff.mpr ⟨hs.toFinset, by simp⟩
  exact exists_real_hom _ (adjoin ℚ s).val

end
end Audit104.Nonstationary
