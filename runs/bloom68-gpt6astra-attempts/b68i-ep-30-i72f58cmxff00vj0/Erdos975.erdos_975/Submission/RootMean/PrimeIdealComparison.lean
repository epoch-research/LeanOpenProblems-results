import Submission.RootMean.RootField
import Submission.RootMean.CanonicalFactor
import Submission.Vendor.TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
At primes not dividing the conductor exponent, roots of the minimal polynomial
of an integral element correspond to ideals of prime norm.  The proof restricts
Kummer–Dedekind to the factors of degree one.  No unramifiedness, squarefreeness,
or Galois assumption is needed.
-/

open Polynomial NumberField UniqueFactorizationMonoid

namespace RootMean975

section LinearFactors

variable {F : Type*} [Field F] [DecidableEq F]

/-- Distinct monic irreducible factors of degree one. -/
noncomputable abbrev LinearFactors (g : F[X]) :=
  {Q : (normalizedFactors g).toFinset // (Q : F[X]).natDegree = 1}

/-- A root gives the monic linear factor `X - C r`, without multiplicities. -/
noncomputable def rootsEquivLinearFactors (g : F[X]) (hg : g ≠ 0) :
    {r : F // g.eval r = 0} ≃ LinearFactors g := by
  classical
  refine
    { toFun := fun r => ⟨⟨X - C r.1, ?_⟩, natDegree_X_sub_C _⟩
      invFun := fun Q => ⟨-((Q.1 : F[X]).coeff 0), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hg]
    exact ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr r.2⟩
  · have hQ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.1.2)
    have heq : (Q.1 : F[X]) = X - C (-((Q.1 : F[X]).coeff 0)) := by
      simpa only [map_neg, sub_neg_eq_add] using hQ.2.1.eq_X_add_C Q.2
    exact dvd_iff_isRoot.mp (heq ▸ hQ.2.2)
  · intro r
    apply Subtype.ext
    simp
  · intro Q
    apply Subtype.ext
    apply Subtype.ext
    have hQ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.1.2)
    simpa only [map_neg, sub_neg_eq_add] using (hQ.2.1.eq_X_add_C Q.2).symm

/-- Reduction of an integer polynomial followed by the root/linear-factor bijection. -/
noncomputable def rootsModEquivLinearFactors (f : ℤ[X]) (p : ℕ) [Fact p.Prime]
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    RootsMod f p ≃ LinearFactors (f.map (Int.castRingHom (ZMod p))) :=
  (Equiv.subtypeEquivRight (fun _ => by rw [eval_map])).trans
    (rootsEquivLinearFactors _ hf)

end LinearFactors

section PrimeNorm

variable {K : Type*} [Field K] [NumberField K]

/-- Norm equal to a rational prime is equivalent to being a prime above it with
residue degree one.  In particular, this includes *all* ideals of that norm. -/
lemma absNorm_eq_prime_iff (I : Ideal (𝓞 K)) {p : ℕ} (hp : p.Prime) :
    Ideal.absNorm I = p ↔
      I.IsPrime ∧ I.LiesOver (Ideal.span {(p : ℤ)}) ∧ I.inertiaDeg ℤ = 1 := by
  constructor
  · intro hI
    have hprime : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm
      (by rw [hI]; exact Nat.irreducible_iff_prime.mpr (Nat.prime_iff.mp hp))
    have hne : I ≠ ⊥ := by
      intro h
      exact hp.ne_zero (hI.symm.trans (h ▸ Ideal.absNorm_bot))
    let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨I, hprime, hne⟩
    have h := hp.pow_eq_iff.mp ((TauCeti.absNorm_eq_rationalPrimeBelow_pow Q).symm.trans hI)
    refine ⟨hprime, ?_, h.2⟩
    apply (Ideal.liesOver_iff _ _).mpr
    change Ideal.span {(p : ℤ)} = Ideal.under ℤ Q.asIdeal
    rw [TauCeti.under_eq_span_rationalPrimeBelow, h.1]
  · rintro ⟨hprime, hover, hdeg⟩
    let := hprime
    let := hover
    rw [← Ideal.pow_inertiaDeg p I, hdeg, pow_one]

/-- The degree-one primes above `p`, as a subtype of the primes-over set. -/
abbrev DegreeOnePrimesOver (K : Type*) [Field K] (p : ℕ) :=
  {I : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) // (I : Ideal (𝓞 K)).inertiaDeg ℤ = 1}

noncomputable def normPrimeIdealsEquivDegreeOne (p : ℕ) (hp : p.Prime) :
    {I : Ideal (𝓞 K) // Ideal.absNorm I = p} ≃ DegreeOnePrimesOver K p where
  toFun I := ⟨⟨I.1, (absNorm_eq_prime_iff I.1 hp).mp I.2 |>.1,
    (absNorm_eq_prime_iff I.1 hp).mp I.2 |>.2.1⟩,
    (absNorm_eq_prime_iff I.1 hp).mp I.2 |>.2.2⟩
  invFun I := ⟨I.1.1, (absNorm_eq_prime_iff I.1.1 hp).mpr ⟨I.1.2.1, I.1.2.2, I.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At every rational prime, the ideal-norm coefficient is bounded by the
field degree.  This does not require a Galois extension or a good-prime hypothesis. -/
theorem idealNormCount_prime_le_finrank (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    NumberField.Odlyzko.idealNormCount K p ≤ Module.finrank ℚ K := by
  let : Fact p.Prime := ⟨hp⟩
  have hspan : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [hp.ne_zero]
  calc
    NumberField.Odlyzko.idealNormCount K p = Nat.card (DegreeOnePrimesOver K p) :=
      Nat.card_congr (normPrimeIdealsEquivDegreeOne p hp)
    _ ≤ Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
      Nat.card_le_card_of_injective (fun I : DegreeOnePrimesOver K p => I.1) Subtype.val_injective
    _ = (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).card := by
      rw [Nat.card_coe_set_eq, ← IsDedekindDomain.coe_primesOverFinset hspan (𝓞 K),
        Set.ncard_coe_finset]
    _ ≤ Module.finrank ℚ K := TauCeti.NumberField.card_primesOverFinset_le_finrank hspan

/-- Kummer–Dedekind restricted to residue degree one. -/
noncomputable def degreeOnePrimesOverEquivLinearFactors (θ : 𝓞 K) {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    DegreeOnePrimesOver K p ≃
      LinearFactors ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).subtypeEquiv fun I => by
    have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hp ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp) I).2
    rw [Equiv.symm_apply_apply] at h
    exact h ▸ Iff.rfl

/-- The full local bijection: roots of the integral minimal polynomial modulo a
good prime correspond to all ideals of that prime norm. -/
noncomputable def rootsModMinpolyEquivNormPrimeIdeals (θ : 𝓞 K) {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    RootsMod (minpoly ℤ θ) p ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = p} :=
  (rootsModEquivLinearFactors _ p (map_monic_ne_zero (minpoly.monic θ.isIntegral))).trans
    ((degreeOnePrimesOverEquivLinearFactors θ hp).symm.trans
      (normPrimeIdealsEquivDegreeOne p Fact.out).symm)

/-- Equality of the first coefficients at every prime away from the exponent. -/
theorem rho_minpoly_eq_idealNormCount (θ : 𝓞 K) {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) :
    rho (minpoly ℤ θ) p = NumberField.Odlyzko.idealNormCount K p :=
  Nat.card_congr (rootsModMinpolyEquivNormPrimeIdeals θ hp)

end PrimeNorm

end RootMean975
