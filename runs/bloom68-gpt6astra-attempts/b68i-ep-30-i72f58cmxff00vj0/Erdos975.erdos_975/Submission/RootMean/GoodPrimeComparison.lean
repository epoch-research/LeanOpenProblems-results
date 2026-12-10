import Submission.RootMean.PrimeIdealComparison

/-!
The root-field comparison at all but finitely many primes, for every irreducible
nonconstant integer polynomial.  The field is `AdjoinRoot (f.map (Int.castRingHom ℚ))`
and the exceptional integer is the leading coefficient times the conductor exponent
of the scaled integral generator.  This proves only the local comparison, not the
summability or positivity needed for an unconditional polynomial root mean.
-/

open Polynomial NumberField

namespace RootMean975

section RationalIrreducibility

variable (f : ℤ[X]) [Fact (Irreducible (f.map (Int.castRingHom ℚ)))]

lemma rootField_natDegree_pos : 0 < f.natDegree := by
  have h := (Fact.out : Irreducible (f.map (Int.castRingHom ℚ))).natDegree_pos
  rwa [natDegree_map_eq_of_injective Int.cast_injective] at h

lemma rootField_goodPrime_conditions {p : ℕ} [Fact p.Prime]
    (hD : ¬ (p : ℤ) ∣ rootFieldExceptionalInteger f) :
    IsUnit ((Int.castRingHom (ZMod p)) f.leadingCoeff) ∧
      ¬ p ∣ RingOfIntegers.exponent (integralRoot f) := by
  constructor
  · apply isUnit_iff_ne_zero.mpr
    intro h
    exact hD (dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) _)
  · intro h
    apply hD
    apply dvd_mul_of_dvd_right
    exact_mod_cast h

/-- The exact good-prime root/ideal bijection for a nonmonic polynomial. -/
noncomputable def rootsModEquivNormPrimeIdeals_rootField {p : ℕ} [Fact p.Prime]
    (hD : ¬ (p : ℤ) ∣ rootFieldExceptionalInteger f) :
    RootsMod f p ≃ {I : Ideal (𝓞 (RootField f)) // Ideal.absNorm I = p} := by
  have h := rootField_goodPrime_conditions f hD
  refine (rootsModIntegralNormalizationEquiv f (rootField_natDegree_pos f) p h.1).trans ?_
  rw [← integralRoot_minpoly f]
  exact rootsModMinpolyEquivNormPrimeIdeals (integralRoot f) h.2

/-- The first-coefficient comparison for the explicit root field and exceptional integer. -/
theorem rho_eq_idealNormCount_rootField {p : ℕ} [Fact p.Prime]
    (hD : ¬ (p : ℤ) ∣ rootFieldExceptionalInteger f) :
    rho f p = NumberField.Odlyzko.idealNormCount (RootField f) p :=
  Nat.card_congr (rootsModEquivNormPrimeIdeals_rootField f hD)

/-- Consequently the canonical correction has zero first coefficient at every good prime. -/
theorem correction_rootField_prime_eq_zero {p : ℕ} [Fact p.Prime]
    (hD : ¬ (p : ℤ) ∣ rootFieldExceptionalInteger f) :
    correction (RootField f) f p = 0 := by
  apply (correction_prime_eq_zero_iff (RootField f) f Fact.out).mpr
  simp [idealCoeff, (Fact.out : p.Prime).ne_zero, rho_eq_idealNormCount_rootField f hD]

/-- An explicit finite set containing every possible exceptional prime. -/
noncomputable def rootFieldBadPrimes : Finset ℕ :=
  (rootFieldExceptionalInteger f).natAbs.primeFactors

lemma mem_rootFieldBadPrimes {p : ℕ} : p ∈ rootFieldBadPrimes f ↔
    p.Prime ∧ (p : ℤ) ∣ rootFieldExceptionalInteger f := by
  have hne : (rootFieldExceptionalInteger f).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (rootFieldExceptionalInteger_ne_zero f)
  rw [rootFieldBadPrimes, Nat.mem_primeFactors_of_ne_zero hne, Int.natCast_dvd]

/-- The actual set of prime-coefficient mismatches is finite. -/
theorem rootField_prime_mismatch_finite :
    {p : ℕ | p.Prime ∧ rho f p ≠ NumberField.Odlyzko.idealNormCount (RootField f) p}.Finite := by
  apply (rootFieldBadPrimes f).finite_toSet.subset
  intro p hp
  apply (mem_rootFieldBadPrimes f).mpr
  refine ⟨hp.1, ?_⟩
  by_contra hD
  let : Fact p.Prime := ⟨hp.1⟩
  exact hp.2 (rho_eq_idealNormCount_rootField f hD)

end RationalIrreducibility

/-- An unconditional local comparison, with only irreducibility and nonconstancy
of the given integer polynomial as hypotheses.  Gauss's lemma supplies the
rational irreducibility instance; the field is the explicit rational root field. -/
theorem exists_rootField_goodPrime_comparison {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) :
    letI : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
    ∃ D : ℤ, D ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
      rho f p = NumberField.Odlyzko.idealNormCount (RootField f) p := by
  let : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
  refine ⟨rootFieldExceptionalInteger f, rootFieldExceptionalInteger_ne_zero f, ?_⟩
  intro p hp hD
  let : Fact p.Prime := ⟨hp⟩
  exact rho_eq_idealNormCount_rootField f hD

/-- A bundled existential interface also recording a generating root and the field degree.
The witness is `RootField f`, not a splitting field. -/
theorem exists_numberField_root_goodPrime_comparison {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) :
    ∃ (K : Type) (field : Field K),
      letI : Field K := field
      ∃ (nf : NumberField K),
        letI : NumberField K := nf
        ∃ (α : K) (D : ℤ),
          aeval α f = 0 ∧ Algebra.adjoin ℚ {α} = ⊤ ∧
          Module.finrank ℚ K = f.natDegree ∧ D ≠ 0 ∧
          ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
            rho f p = NumberField.Odlyzko.idealNormCount K p := by
  let : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨irreducible_rat_map hf hd⟩
  refine ⟨RootField f, inferInstance, inferInstance,
    AdjoinRoot.root (f.map (Int.castRingHom ℚ)), rootFieldExceptionalInteger f,
    rootField_root_aeval f, AdjoinRoot.adjoinRoot_eq_top, rootField_finrank f,
    rootFieldExceptionalInteger_ne_zero f, ?_⟩
  intro p hp hD
  let : Fact p.Prime := ⟨hp⟩
  exact rho_eq_idealNormCount_rootField f hD

end RootMean975
