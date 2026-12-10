import Submission.RootArithmetic

/-!
# From roots modulo good primes to number-field ideals

Kummer–Dedekind identifies factors of the reduction of a minimal polynomial
with primes above a rational prime. This file restricts that correspondence
to *linear* factors and obtains the exact equality between the integer root
count and the number of ideals of norm `p`, whenever `p` does not divide the
conductor exponent of the chosen integral element.

A second result treats nonmonic polynomials locally: integral normalization
preserves the root count at every modulus where the leading coefficient is a
unit. Neither assertion assumes a root-mean asymptotic.
-/

noncomputable section

open Polynomial Finset Ideal NumberField UniqueFactorizationMonoid

namespace Erdos975.RootIdealBridge

open PolynomialCongruences RootArithmetic

/-- Roots of a nonzero polynomial correspond to its distinct monic linear factors.
This counts factors without multiplicity, including at ramified primes. -/
def rootsEquivLinearFactors {F : Type*} [Field F] [DecidableEq F]
    (g : Polynomial F) (hg : g ≠ 0) :
    {r : F // g.eval r = 0} ≃
      {Q : ↥(normalizedFactors g).toFinset // (Q : Polynomial F).natDegree = 1} where
  toFun r := ⟨⟨X - C r.val, by
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hg]
    exact ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr r.property⟩⟩,
      natDegree_X_sub_C _⟩
  invFun Q := ⟨-(Q.val.val.coeff 0), by
    have hQ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.val.property)
    have heq := hQ.2.1.eq_X_add_C Q.property
    apply (dvd_iff_isRoot.mp ?_)
    convert hQ.2.2 using 1
    rw [heq]
    simp⟩
  left_inv r := by
    apply Subtype.ext
    simp
  right_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    have hQ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.val.property)
    simpa using (hQ.2.1.eq_X_add_C Q.property).symm

/-- The prime ideals above `p` whose residue field has degree one over `𝔽ₚ`. -/
abbrev DegreeOnePrimes (K : Type*) [Field K] (p : ℕ) :=
  {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) // (P : Ideal (𝓞 K)).inertiaDeg ℤ = 1}

/-- Kummer–Dedekind restricted to degree one. -/
def degreeOnePrimesEquivRoots {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (hp : ¬p ∣ RingOfIntegers.exponent θ) :
    DegreeOnePrimes K p ≃ RootsMod (minpoly ℤ θ) p := by
  classical
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp
  have hi (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
      (P : Ideal (𝓞 K)).inertiaDeg ℤ = (e P : Polynomial (ZMod p)).natDegree := by
    have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hp (e P).property
    change (e.symm (e P) : Ideal (𝓞 K)).inertiaDeg ℤ =
      (e P : Polynomial (ZMod p)).natDegree at h
    simpa only [Equiv.symm_apply_apply] using h
  refine (e.subtypeEquiv (q := fun Q : ↥(RingOfIntegers.monicFactorsMod θ p) =>
      (Q : Polynomial (ZMod p)).natDegree = 1)
    (fun P => by rw [hi P])).trans ?_
  exact (rootsEquivLinearFactors _ (Polynomial.map_monic_ne_zero
    (minpoly.monic θ.isIntegral))).symm

/-- Ideals of prime norm are precisely the degree-one primes above that prime. -/
def degreeOnePrimesEquivNorm {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    DegreeOnePrimes K p ≃ {I : Ideal (𝓞 K) // absNorm I = p} where
  toFun P := ⟨P.val.val, by
    let : P.val.val.IsPrime := P.val.property.1
    let : P.val.val.LiesOver (span {(p : ℤ)}) := P.val.property.2
    simpa only [P.property, pow_one] using (Ideal.pow_inertiaDeg p P.val.val).symm⟩
  invFun I := by
    have hp : p.Prime := Fact.out
    have hI : (absNorm I.val).Prime := I.property.symm ▸ hp
    let : I.val.IsPrime := Ideal.isPrime_of_irreducible_absNorm
      ((Nat.irreducible_iff_nat_prime _).mpr hI)
    let : I.val.LiesOver (span {(p : ℤ)}) := by
      apply (Ideal.liesOver_iff _ _).mpr
      simpa only [I.property, Ideal.under_def] using Ideal.span_singleton_absNorm hI
    refine ⟨⟨I.val, ⟨inferInstance, inferInstance⟩⟩, ?_⟩
    apply Nat.pow_right_injective hp.two_le
    simpa only [pow_one, I.property] using Ideal.pow_inertiaDeg p I.val
  left_inv P := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv I := by apply Subtype.ext; rfl

/-- **The prime-level root/ideal bridge.** Away from the conductor exponent,
the coefficient of `p⁻ˢ` in the root Dirichlet series is exactly the coefficient
of `p⁻ˢ` in the Dedekind zeta function. -/
theorem rootCount_minpoly_eq_card_ideals_norm {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (hp : ¬p ∣ RingOfIntegers.exponent θ) :
    rootCount (minpoly ℤ θ) p = Nat.card {I : Ideal (𝓞 K) // absNorm I = p} := by
  rw [rootCount_eq_card_rootsMod, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((degreeOnePrimesEquivRoots θ p hp).symm.trans
    (degreeOnePrimesEquivNorm p))

/-- An explicit finite exceptional set, provided the conductor exponent is nonzero. -/
theorem rootCount_minpoly_eq_card_ideals_norm_outside_finite_set
    {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : RingOfIntegers.exponent θ ≠ 0) {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ (RingOfIntegers.exponent θ).primeFactors) :
    rootCount (minpoly ℤ θ) p = Nat.card {I : Ideal (𝓞 K) // absNorm I = p} := by
  let : Fact p.Prime := ⟨hp⟩
  exact rootCount_minpoly_eq_card_ideals_norm θ p (fun h =>
    hgood (Nat.mem_primeFactors.mpr ⟨hp, h, hθ⟩))

/-- Integral normalization rescales roots by a unit. This works over every
residue ring, not just prime fields. -/
def rootsModIntegralNormalizationEquiv (f : Polynomial ℤ) (hf : 1 ≤ f.natDegree)
    (q : ℕ) (hunit : IsUnit (f.leadingCoeff : ZMod q)) :
    RootsMod f q ≃ RootsMod f.integralNormalization q := by
  let u := hunit.unit
  refine (u.mulLeft).subtypeEquiv ?_
  intro x
  change (f.map (Int.castRingHom (ZMod q))).eval x = 0 ↔
    (f.integralNormalization.map (Int.castRingHom (ZMod q))).eval (↑u * x) = 0
  rw [show (u : ZMod q) = f.leadingCoeff from hunit.unit_spec]
  simp only [Polynomial.eval_map]
  have heval := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hf
    (Int.castRingHom (ZMod q)) x
  simp only [Int.coe_castRingHom] at heval
  rw [heval]
  exact (IsUnit.mul_right_eq_zero (hunit.pow _) ).symm

/-- The nonmonic-to-monic reduction at moduli coprime to the leading coefficient. -/
theorem rootCount_integralNormalization (f : Polynomial ℤ) (hf : 1 ≤ f.natDegree)
    (q : ℕ) (hunit : IsUnit (f.leadingCoeff : ZMod q)) :
    rootCount f.integralNormalization q = rootCount f q := by
  by_cases hq : q = 0
  · simp [hq]
  let : NeZero q := ⟨hq⟩
  rw [rootCount_eq_card_rootsMod, rootCount_eq_card_rootsMod]
  exact Fintype.card_congr (rootsModIntegralNormalizationEquiv f hf q hunit).symm

/-- An integral primitive element has nonzero conductor exponent. A nonzero
power-basis discriminant supplies an integer in the conductor. -/
theorem exponent_ne_zero_of_powerBasis {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (B : PowerBasis ℚ K) (hB : B.gen = (θ : K)) :
    RingOfIntegers.exponent θ ≠ 0 := by
  classical
  have hint : IsIntegral ℤ B.gen := hB.symm ▸ θ.isIntegral_coe
  have hdint : IsIntegral ℤ (Algebra.discr ℚ B.basis) :=
    Algebra.discr_isIntegral ℚ (fun i => by rw [B.basis_eq_pow]; exact hint.pow _)
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdint
  have hd0 : d ≠ (0 : ℤ) := by
    intro hz
    have hd' := Algebra.discr_not_zero_of_basis ℚ B.basis
    apply hd'
    rw [← hd, hz, map_zero]
  have hdmem : (d : 𝓞 K) ∈ conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro y
    have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint y.isIntegral_coe
    rw [hB, ← hd, algebraMap_smul] at h
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at h ⊢
    obtain ⟨g, hg⟩ := h
    refine ⟨g, ?_⟩
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← Polynomial.aeval_algebraMap_apply]
    simpa only [Algebra.smul_def, algebraMap_int_eq, Int.coe_castRingHom, map_intCast, NumberField.RingOfIntegers.coe_eq_algebraMap,
      map_mul] using hg
  have hdiv : (RingOfIntegers.exponent θ : ℤ) ∣ d := by
    simpa only [RingOfIntegers.exponent] using (Int.cast_mem_ideal_iff.mp hdmem)
  intro hzero
  exact hd0 (by simpa [hzero] using hdiv)

/-- A version of the finite-prime bridge that uses a rational power basis rather
than assuming nonvanishing of the conductor exponent. -/
theorem rootCount_minpoly_eq_card_ideals_norm_of_powerBasis
    {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (B : PowerBasis ℚ K) (hB : B.gen = (θ : K)) {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ (RingOfIntegers.exponent θ).primeFactors) :
    rootCount (minpoly ℤ θ) p = Nat.card {I : Ideal (𝓞 K) // absNorm I = p} :=
  rootCount_minpoly_eq_card_ideals_norm_outside_finite_set θ
    (exponent_ne_zero_of_powerBasis θ B hB) hp hgood

/-- At a prime not dividing the leading coefficient, the integral normalization
has exactly the same root count. -/
theorem rootCount_integralNormalization_prime (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {p : ℕ} (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    rootCount f.integralNormalization p = rootCount f p := by
  let : Fact p.Prime := ⟨hp⟩
  apply rootCount_integralNormalization f hf p
  apply isUnit_iff_ne_zero.mpr
  exact fun h => hgood ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

end Erdos975.RootIdealBridge
