import Submission.RootNumberField
import Submission.IdealLocalFactors

/-!
# Comparing root counts and ideal-norm coefficients at good primes

A root of a polynomial over a field corresponds to a monic linear normalized
factor. Kummer--Dedekind identifies the normalized factors of an integral
minimal polynomial modulo a good prime with the prime ideals above that prime,
and identifies their degrees with inertia degrees. Finally, inertia-degree-one
prime ideals above `p` are exactly the integral ideals of absolute norm `p`.

For `RootNumberField.K f`, the integral generator has minimal polynomial
`f.integralNormalization`. Away from the leading coefficient, normalization
does not change the root count. Thus the only excluded primes divide the
product of `f.leadingCoeff.natAbs` and the nonzero conductor exponent of
`RootNumberField.theta f`. The exceptional set is given explicitly as the
prime factors of this nonzero product.
-/

open Polynomial NumberField

namespace Erdos975

noncomputable section

/-- Distinct roots correspond to distinct monic linear normalized factors;
no separability hypothesis is needed. -/
def rootsEquivLinearNormalizedFactors {F : Type*} [Field F] [DecidableEq F]
    (g : Polynomial F) (hg : g ≠ 0) :
    {x : F // g.eval x = 0} ≃
      {Q : ↥((UniqueFactorizationMonoid.normalizedFactors g).toFinset) //
        Q.1.natDegree = 1} := by
  classical
  refine
    { toFun := fun x ↦ ⟨⟨X - C x.1, ?_⟩, natDegree_X_sub_C x.1⟩
      invFun := fun Q ↦ ⟨-Q.1.1.coeff 0, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hg).mpr
      ⟨irreducible_X_sub_C x.1, monic_X_sub_C x.1, dvd_iff_isRoot.mpr x.2⟩)
  · have hQ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.1.2)
    have hlin : Q.1.1 = X - C (-Q.1.1.coeff 0) := by
      simpa only [map_neg, sub_neg_eq_add] using hQ.2.1.eq_X_add_C Q.2
    apply dvd_iff_isRoot.mp
    rw [← hlin]
    exact hQ.2.2
  · intro x
    apply Subtype.ext
    simp
  · intro Q
    apply Subtype.ext
    apply Subtype.ext
    have hQ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.1.2)
    simpa only [map_neg, sub_neg_eq_add] using (hQ.2.1.eq_X_add_C Q.2).symm

section NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- A prime ideal above `p` has norm `p` exactly when its inertia degree is one. -/
theorem primeIdealsOver_absNorm_eq_prime_iff {p : ℕ} (hp : p.Prime)
    (P : PrimeIdealsOver K p) :
    Ideal.absNorm P.1 = p ↔ P.1.inertiaDeg ℤ = 1 := by
  rw [primeIdealsOver_absNorm K P]
  exact ⟨fun h ↦ Nat.pow_right_injective hp.two_le (h.trans (pow_one p).symm),
    fun h ↦ by rw [h, pow_one]⟩

private theorem mem_primesOver_of_absNorm_eq_prime {p : ℕ} (hp : p.Prime)
    {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = p) :
    I ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
  have hprime : (Ideal.absNorm I).Prime := hI.symm ▸ hp
  refine ⟨Ideal.isPrime_of_irreducible_absNorm
    ((Nat.irreducible_iff_nat_prime _).mpr hprime), ⟨?_⟩⟩
  simpa only [hI, Ideal.under_def] using Ideal.span_singleton_absNorm hprime

/-- Forgetting the prime-ideal structure identifies inertia-degree-one primes
above `p` with all ideals of norm `p`. -/
def primeIdealsOverInertiaOneEquivNorm {p : ℕ} (hp : p.Prime) :
    {P : PrimeIdealsOver K p // P.1.inertiaDeg ℤ = 1} ≃
      {I : Ideal (𝓞 K) // Ideal.absNorm I = p} where
  toFun P := ⟨P.1.1, (primeIdealsOver_absNorm_eq_prime_iff K hp P.1).mpr P.2⟩
  invFun I :=
    let P : PrimeIdealsOver K p := ⟨I.1, mem_primesOver_of_absNorm_eq_prime K hp I.2⟩
    ⟨P, (primeIdealsOver_absNorm_eq_prime_iff K hp P).mp I.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The degree-one restriction of the Kummer--Dedekind equivalence. -/
def linearFactorsEquivPrimeIdealsOverInertiaOne (θ : 𝓞 K) {p : ℕ}
    [Fact p.Prime] (hgood : ¬ p ∣ RingOfIntegers.exponent θ) :
    {Q : ↥(RingOfIntegers.monicFactorsMod θ p) // Q.1.natDegree = 1} ≃
      {P : PrimeIdealsOver K p // P.1.inertiaDeg ℤ = 1} := by
  refine (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hgood).symm.subtypeEquiv ?_
  intro Q
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hgood Q.2]

/-- Roots of an integral minimal polynomial modulo a good prime are in
bijection with all integral ideals of norm that prime. -/
def minpolyRootsEquivNormPrime (θ : 𝓞 K) {p : ℕ} [Fact p.Prime]
    (hgood : ¬ p ∣ RingOfIntegers.exponent θ) :
    {x : ZMod p // (minpoly ℤ θ).eval₂ (Int.castRingHom (ZMod p)) x = 0} ≃
      {I : Ideal (𝓞 K) // Ideal.absNorm I = p} := by
  let e : {x : ZMod p // (minpoly ℤ θ).eval₂ (Int.castRingHom (ZMod p)) x = 0} ≃
      {x : ZMod p // ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).eval x = 0} :=
    Equiv.subtypeEquivRight (fun _ ↦ by rw [Polynomial.eval_map])
  exact e.trans ((rootsEquivLinearNormalizedFactors
    ((minpoly ℤ θ).map (Int.castRingHom (ZMod p)))
    (Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral))).trans
      ((linearFactorsEquivPrimeIdealsOverInertiaOne K θ hgood).trans
        (primeIdealsOverInertiaOneEquivNorm K (Fact.out : p.Prime))))

/-- The natural-number count form of the good-prime comparison for a minimal
polynomial. -/
theorem residueCount_minpoly_eq_idealNormCount (θ : 𝓞 K) {p : ℕ}
    (hp : p.Prime) (hgood : ¬ p ∣ RingOfIntegers.exponent θ) :
    residueCount (polynomialDivisibility (minpoly ℤ θ)) p = idealNormCount K p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [residueCount_polynomial_eq_nat_card _ hp.pos]
  exact Nat.card_congr (minpolyRootsEquivNormPrime K θ hgood)

/-- The arithmetic functions attached to a minimal polynomial and its number
field agree at primes not dividing the conductor exponent. -/
theorem polynomialRootArithmetic_minpoly_eq_idealNormArithmetic (θ : 𝓞 K) {p : ℕ}
    (hp : p.Prime) (hgood : ¬ p ∣ RingOfIntegers.exponent θ) :
    polynomialRootArithmetic (minpoly ℤ θ) p = idealNormArithmetic K p := by
  rw [polynomialRootArithmetic_apply, residueCount_minpoly_eq_idealNormCount K θ hp hgood,
    idealNormArithmetic_apply K hp.pos]
  rfl

end NumberField

namespace RootNumberField

variable (f : Polynomial ℤ) [Fact (Irreducible (f.map (Int.castRingHom ℚ)))]

/-- A nonzero integer whose prime divisors contain every exceptional prime. -/
def goodPrimeModulus : ℕ :=
  f.leadingCoeff.natAbs * RingOfIntegers.exponent (theta f)

/-- Both factors in the exceptional-prime modulus are nonzero. -/
theorem goodPrimeModulus_ne_zero : goodPrimeModulus f ≠ 0 :=
  mul_ne_zero (Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero f)) (exponent_theta_ne_zero f)

/-- The explicit finite exceptional set: prime divisors of the leading
coefficient or of the conductor exponent of the integral generator. -/
def badPrimes : Finset ℕ := (goodPrimeModulus f).primeFactors

theorem mem_badPrimes_iff (p : ℕ) :
    p ∈ badPrimes f ↔ p.Prime ∧
      (p ∣ f.leadingCoeff.natAbs ∨ p ∣ RingOfIntegers.exponent (theta f)) := by
  rw [badPrimes, Nat.mem_primeFactors_of_ne_zero (goodPrimeModulus_ne_zero f)]
  exact and_congr_right (fun hp ↦ hp.dvd_mul)

/-- At a prime avoiding the leading coefficient and conductor exponent, the
natural root count equals the number of integral ideals of norm that prime. -/
theorem residueCount_eq_idealNormCount (hdeg : 0 < f.natDegree) {p : ℕ}
    (hp : p.Prime) (hlc : ¬ p ∣ f.leadingCoeff.natAbs)
    (hexp : ¬ p ∣ RingOfIntegers.exponent (theta f)) :
    residueCount (polynomialDivisibility f) p = idealNormCount (K f) p := by
  rw [residueCount_polynomial_integralNormalization f hdeg hp.pos
    (hp.coprime_iff_not_dvd.mpr hlc), ← minpoly_theta f]
  exact residueCount_minpoly_eq_idealNormCount (K f) (theta f) hp hexp

/-- The good-prime comparison of the two real-valued arithmetic functions.
The `Fact` instance is the canonical one installed using `irreducibleFact`. -/
theorem polynomialRootArithmetic_eq_idealNormArithmetic (hdeg : 0 < f.natDegree)
    {p : ℕ} (hp : p.Prime) (hlc : ¬ p ∣ f.leadingCoeff.natAbs)
    (hexp : ¬ p ∣ RingOfIntegers.exponent (theta f)) :
    polynomialRootArithmetic f p = idealNormArithmetic (K f) p := by
  rw [polynomialRootArithmetic_apply, residueCount_eq_idealNormCount f hdeg hp hlc hexp,
    idealNormArithmetic_apply (K f) hp.pos]
  rfl

/-- A single nondivisibility hypothesis packages the two good-prime conditions. -/
theorem polynomialRootArithmetic_eq_idealNormArithmetic_of_not_dvd
    (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime)
    (hgood : ¬ p ∣ goodPrimeModulus f) :
    polynomialRootArithmetic f p = idealNormArithmetic (K f) p := by
  apply polynomialRootArithmetic_eq_idealNormArithmetic f hdeg hp
  · exact fun h ↦ hgood (dvd_mul_of_dvd_left h _)
  · exact fun h ↦ hgood (dvd_mul_of_dvd_right h _)

/-- Equality at every prime outside the explicit finite exceptional set. -/
theorem polynomialRootArithmetic_eq_idealNormArithmetic_of_not_mem_badPrimes
    (hdeg : 0 < f.natDegree) {p : ℕ} (hp : p.Prime) (hgood : p ∉ badPrimes f) :
    polynomialRootArithmetic f p = idealNormArithmetic (K f) p := by
  apply polynomialRootArithmetic_eq_idealNormArithmetic_of_not_dvd f hdeg hp
  intro hd
  exact hgood ((Nat.mem_primeFactors_of_ne_zero (goodPrimeModulus_ne_zero f)).mpr ⟨hp, hd⟩)

end RootNumberField

/-- An explicit-hypothesis version that installs the canonical number-field
instance from irreducibility and positive degree. -/
theorem polynomialRootArithmetic_eq_idealNormArithmetic_of_good_prime
    (f : Polynomial ℤ) (hf : Irreducible f) (hdeg : 0 < f.natDegree)
    {p : ℕ} (hp : p.Prime) :
    letI := RootNumberField.irreducibleFact f hf hdeg
    (¬ p ∣ f.leadingCoeff.natAbs) →
      (¬ p ∣ RingOfIntegers.exponent (RootNumberField.theta f)) →
        polynomialRootArithmetic f p = idealNormArithmetic (RootNumberField.K f) p := by
  let := RootNumberField.irreducibleFact f hf hdeg
  exact RootNumberField.polynomialRootArithmetic_eq_idealNormArithmetic f hdeg hp

/-- A nonzero exceptional modulus exists for every irreducible nonconstant
integer polynomial, with the number field fixed to `RootNumberField.K f`. -/
theorem exists_modulus_polynomialRootArithmetic_eq_idealNormArithmetic
    (f : Polynomial ℤ) (hf : Irreducible f) (hdeg : 0 < f.natDegree) :
    letI := RootNumberField.irreducibleFact f hf hdeg
    ∃ D : ℕ, D ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ D →
      polynomialRootArithmetic f p = idealNormArithmetic (RootNumberField.K f) p := by
  let := RootNumberField.irreducibleFact f hf hdeg
  exact ⟨RootNumberField.goodPrimeModulus f, RootNumberField.goodPrimeModulus_ne_zero f,
    fun _ hp hgood ↦
      RootNumberField.polynomialRootArithmetic_eq_idealNormArithmetic_of_not_dvd f hdeg hp hgood⟩

/-- Finite-exceptional-set form of the comparison, requiring no instance
arguments from the caller. -/
theorem exists_finset_polynomialRootArithmetic_eq_idealNormArithmetic
    (f : Polynomial ℤ) (hf : Irreducible f) (hdeg : 0 < f.natDegree) :
    letI := RootNumberField.irreducibleFact f hf hdeg
    ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
      polynomialRootArithmetic f p = idealNormArithmetic (RootNumberField.K f) p := by
  let := RootNumberField.irreducibleFact f hf hdeg
  exact ⟨RootNumberField.badPrimes f, fun _ hp hgood ↦
    RootNumberField.polynomialRootArithmetic_eq_idealNormArithmetic_of_not_mem_badPrimes
      f hdeg hp hgood⟩

/-- A `Set.Finite` version of the finite-exceptional-set theorem. -/
theorem exists_finite_set_polynomialRootArithmetic_eq_idealNormArithmetic
    (f : Polynomial ℤ) (hf : Irreducible f) (hdeg : 0 < f.natDegree) :
    letI := RootNumberField.irreducibleFact f hf hdeg
    ∃ S : Set ℕ, S.Finite ∧ ∀ p : ℕ, p.Prime → p ∉ S →
      polynomialRootArithmetic f p = idealNormArithmetic (RootNumberField.K f) p := by
  let := RootNumberField.irreducibleFact f hf hdeg
  obtain ⟨S, hS⟩ := exists_finset_polynomialRootArithmetic_eq_idealNormArithmetic f hf hdeg
  exact ⟨(S : Set ℕ), S.finite_toSet, hS⟩

end

end Erdos975
