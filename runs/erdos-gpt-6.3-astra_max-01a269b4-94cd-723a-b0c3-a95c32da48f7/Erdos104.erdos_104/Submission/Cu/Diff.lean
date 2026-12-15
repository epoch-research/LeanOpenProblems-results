import Mathlib

namespace Erdos104.Cu

open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Deform a transcendental element by adding the power-series variable, fixing the base field. -/
theorem exists_deform (k : Subfield K) (x : K) (hx : ¬ IsAlgebraic k x) :
    ∃ σ : K →+* PowerSeries K, (∀ y : K, PowerSeries.constantCoeff (σ y) = y) ∧
      (∀ y ∈ k, σ y = PowerSeries.C y) ∧ σ x = PowerSeries.C x + PowerSeries.X := by
  -- K is formally smooth over k[x], via the intermediate field k(x).
  let R := Algebra.adjoin k {x}
  let F := IntermediateField.adjoin k {x}
  have : Algebra.FormallySmooth F K := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    have := hs.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable hs.1
  have : Algebra.FormallySmooth R F := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallySmooth R K := .comp _ F _

  -- The substitution on k[x] reduces to its inclusion in K modulo X.
  let f : R →ₐ[k] PowerSeries K := (Polynomial.aeval (C x + X)).comp
    (Polynomial.algEquivOfTranscendental k x hx).symm.toAlgHom
  have hfx : f ⟨x, Algebra.self_mem_adjoin_singleton k x⟩ = C x + X := by
    simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [Polynomial.algEquivOfTranscendental_symm_gen k x hx, Polynomial.aeval_X]
  let π : PowerSeries K →ₐ[k] K :=
    { toRingHom := constantCoeff
      commutes' := fun r ↦ constantCoeff_C (algebraMap k K r) }
  have hf : π.comp f = R.val := by
    apply AlgHom.adjoin_ext
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    change constantCoeff (f ⟨x, _⟩) = x
    rw [hfx, map_add, constantCoeff_C, constantCoeff_X, add_zero]

  -- Lift the identity map modulo X using X-adic completeness.
  let : Algebra R (PowerSeries K) := f.toRingHom.toAlgebra
  let I : Ideal (PowerSeries K) := Ideal.span {X}
  have heq (p q : PowerSeries K) :
      Ideal.Quotient.mk I p = Ideal.Quotient.mk I q ↔ constantCoeff p = constantCoeff q := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero]
  -- Use the quotient algebra induced by `f`, not the one induced by the inclusion in K.
  let : Algebra R (PowerSeries K ⧸ I) := Ideal.instAlgebraQuotient _ I
  let g : K →ₐ[R] PowerSeries K ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp C
      commutes' := fun r ↦ (heq (C (r : K)) (f r)).mpr
        ((constantCoeff_C (r : K)).trans (AlgHom.congr_fun hf r).symm) }
  obtain ⟨σ, hσ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete g
  have hσR (r : R) : σ r = f r := σ.commutes r
  refine ⟨σ.toRingHom, ?_, ?_, (hσR _).trans hfx⟩
  · intro y
    exact ((heq (σ y) (C y)).mp (AlgHom.congr_fun hσ y)).trans (constantCoeff_C y)
  · intro y hy
    exact (hσR (algebraMap k R ⟨y, hy⟩)).trans
      ((f.commutes ⟨y, hy⟩).trans PowerSeries.algebraMap_apply)

/-- Algebraicity in characteristic zero is detected by the derivations vanishing on `k`. -/
theorem alg_iff_der (k : Subfield K) (x : K) :
    IsAlgebraic k x ↔ ∀ D : Derivation ℚ K K, (∀ y ∈ k, D y = 0) → D x = 0 := by
  constructor
  · intro hx D hD
    -- Vanishing on the base makes D a k-derivation.
    let d : Derivation k K K := Derivation.mk'
      { toFun := D
        map_add' := map_add D
        map_smul' := by
          intro r y
          change D ((r : K) * y) = (r : K) • D y
          rw [D.leibniz, hD r r.2, smul_zero, add_zero] } D.leibniz
    -- Differentiating the minimal polynomial gives p'(x) D(x) = 0, with p'(x) ≠ 0.
    have hsep := PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral)
    have hd := d.map_aeval (minpoly k x) x
    rw [minpoly.aeval, map_zero, smul_eq_mul] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval k x))
  · intro h
    by_contra hx
    obtain ⟨σ, h0, hk, hx'⟩ := exists_deform k x hx
    -- The linear coefficient of σ is a derivation since its constant coefficient is the identity.
    let D : Derivation ℚ K K := Derivation.mk'
      ((coeff 1).toAddMonoidHom.comp σ.toAddMonoidHom).toRatLinearMap (by
        intro a b
        change coeff 1 (σ (a * b)) = a • coeff 1 (σ b) + b • coeff 1 (σ a)
        rw [map_mul, coeff_one_mul, h0, h0, smul_eq_mul, smul_eq_mul]
        ac_rfl)
    have hD (y : K) : D y = coeff 1 (σ y) := rfl
    have hz := h D (fun y hy ↦ by simp [hD, hk y hy])
    simp [hD, hx'] at hz

end Erdos104.Cu
