import Submission.PolynomialRootBridge

/-!
# A number field attached to an arbitrary irreducible integer polynomial

For every nonconstant irreducible `f ∈ ℤ[X]` we construct a number field and a
finite set of rational primes outside which `ρ_f(p)` is exactly the number of
integral ideals of norm `p`. Nonmonic polynomials are handled by replacing a
root `α` by the integral primitive element `f.leadingCoeff * α`.

This is the first-coefficient cancellation needed for a comparison of Euler
products. It does not by itself give convergence of the higher coefficients
or a root-mean theorem.
-/

noncomputable section

open Polynomial Finset Ideal NumberField

namespace Erdos975.RootIdealBridge

open PolynomialCongruences

/-- The integral normalization is the minimal polynomial of an integral
primitive element of a number field, even when the original polynomial is
not monic. The conductor exponent is nonzero. -/
theorem exists_integralNormalization_model (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 1 ≤ f.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K) (B : PowerBasis ℚ K),
      B.gen = (θ : K) ∧ minpoly ℤ θ = f.integralNormalization ∧
        RingOfIntegers.exponent θ ≠ 0 := by
  let g : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hg : Irreducible g :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hf.isPrimitive (by omega))).mp hf
  let : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have hα : aeval α f = 0 := by
    have h : aeval α g = 0 := by
      exact (AdjoinRoot.aeval_eq g).trans (AdjoinRoot.mk_self)
    simpa only [g, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] using h
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero
  have hlcK : (f.leadingCoeff : K) ≠ 0 := by exact_mod_cast hlc
  let β : K := (f.leadingCoeff : K) * α
  have hβ : aeval β f.integralNormalization = 0 := by
    have h := Polynomial.integralNormalization_aeval_eq_zero hα
      (fun x h => (FaithfulSMul.algebraMap_injective ℤ K)
        (h.trans (map_zero _).symm))
    change aeval β f.integralNormalization = 0 at h
    exact h
  have hβint : IsIntegral ℤ β := ⟨f.integralNormalization,
    Polynomial.monic_integralNormalization hf.ne_zero, hβ⟩
  let θ : 𝓞 K := ⟨β, hβint⟩
  have hβgen : Algebra.adjoin ℚ ({β} : Set K) = ⊤ := by
    apply top_unique
    have hroot : Algebra.adjoin ℚ ({α} : Set K) = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [← hroot]
    apply Algebra.adjoin_le
    intro x hx
    have hx' : x = α := Set.mem_singleton_iff.mp hx
    subst x
    have hmem : β ∈ Algebra.adjoin ℚ ({β} : Set K) := Algebra.subset_adjoin rfl
    have h := (Algebra.adjoin ℚ ({β} : Set K)).smul_mem hmem
      ((f.leadingCoeff : ℚ)⁻¹)
    change α ∈ Algebra.adjoin ℚ ({β} : Set K)
    simpa only [β, Algebra.smul_def, map_inv₀, map_intCast,
      inv_mul_cancel_left₀ hlcK] using h
  let B : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop hβint.tower_top hβgen
  have hB : B.gen = (θ : K) := PowerBasis.ofAdjoinEqTop_gen _ _
  have hmin : minpoly ℤ θ = f.integralNormalization := by
    have hzero : aeval θ f.integralNormalization = 0 := by
      apply RingOfIntegers.coe_injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
      exact hβ
    have hdiv : minpoly ℤ θ ∣ f.integralNormalization :=
      minpoly.isIntegrallyClosed_dvd θ.isIntegral hzero
    have hclosed := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral
    have hminDeg : (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
      rw [← Polynomial.natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
        (minpoly ℤ θ), ← hclosed]
      change (minpoly ℚ (θ : K)).natDegree = Module.finrank ℚ K
      rw [← hB, B.natDegree_minpoly, B.finrank]
    have hdim : Module.finrank ℚ K = f.natDegree := by
      rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic θ.isIntegral) (Polynomial.monic_integralNormalization hf.ne_zero)
      hdiv (by rw [Polynomial.natDegree_integralNormalization, hminDeg, hdim])).symm
  exact ⟨K, inferInstance, inferInstance, θ, B, hB, hmin,
    exponent_ne_zero_of_powerBasis θ B hB⟩

/-- **General good-prime bridge.** Every nonconstant irreducible integer
polynomial has a number field for which its root count agrees with the
Dedekind-zeta coefficients at all but finitely many rational primes. -/
theorem exists_numberField_rootCount_eq_norm (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 1 ≤ f.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (bad : Finset ℕ),
      ∀ p : ℕ, p.Prime → p ∉ bad →
        rootCount f p = Nat.card {I : Ideal (𝓞 K) // absNorm I = p} := by
  obtain ⟨K, hK, hNF, θ, B, hB, hmin, hexp⟩ := exists_integralNormalization_model f hf hdeg
  refine ⟨K, hK, hNF,
    f.leadingCoeff.natAbs.primeFactors ∪ (RingOfIntegers.exponent θ).primeFactors, ?_⟩
  intro p hp hbad
  have hbad' : p ∉ f.leadingCoeff.natAbs.primeFactors ∧
      p ∉ (RingOfIntegers.exponent θ).primeFactors := by
    simpa only [Finset.mem_union, not_or] using hbad
  have hlc : ¬ (p : ℤ) ∣ f.leadingCoeff := by
    intro h
    exact hbad'.1 (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp h,
      fun hz => hf.ne_zero (Polynomial.leadingCoeff_eq_zero.mp (Int.natAbs_eq_zero.mp hz))⟩)
  rw [← rootCount_integralNormalization_prime f hdeg hp hlc, ← hmin]
  exact rootCount_minpoly_eq_card_ideals_norm_outside_finite_set θ hexp hp hbad'.2

end Erdos975.RootIdealBridge
