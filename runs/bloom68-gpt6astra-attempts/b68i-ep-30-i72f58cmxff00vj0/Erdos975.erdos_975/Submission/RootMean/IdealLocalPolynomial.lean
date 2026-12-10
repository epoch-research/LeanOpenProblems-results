import Submission.RootMean.IdealCoefficientAlgebra
import Submission.Vendor.TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
For a rational prime, the inverse ideal-count factor is the finite polynomial
`∏ P | p, (1 - X ^ f(P/p))`.  The polynomial is valid at ramified primes too.
-/

open NumberField IsDedekindDomain Polynomial
open scoped nonZeroDivisors

namespace RootMean975

variable (K : Type*) [Field K] [NumberField K]
variable (p : ℕ) [Fact p.Prime]

lemma primeSpan_ne_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
  simp [(Fact.out : p.Prime).ne_zero]

/-- Primes over `p`, embedded into the height-one spectrum. -/
noncomputable def primeOverEmbedding :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↪ HeightOneSpectrum (𝓞 K) where
  toFun P := ⟨P.1, P.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot (primeSpan_ne_bot p) P.1⟩
  inj' := fun _ _ h => Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

/-- The finite set of all primes over `p`, without choosing or ordering the primes. -/
noncomputable def primesAbove : Finset (HeightOneSpectrum (𝓞 K)) :=
  Finset.univ.map (primeOverEmbedding K p)

lemma rationalPrimeBelow_primeOverEmbedding
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    TauCeti.rationalPrimeBelow (primeOverEmbedding K p P) = p := by
  change Ideal.absNorm (Ideal.under ℤ P.1) = p
  rw [← (Ideal.liesOver_iff P.1 _).mp P.2.2]
  simp

lemma mem_primesAbove (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ primesAbove K p ↔ TauCeti.rationalPrimeBelow P = p := by
  classical
  constructor
  · intro hP
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hP
    exact rationalPrimeBelow_primeOverEmbedding K p Q
  · intro hP
    have hlie : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, TauCeti.under_eq_span_rationalPrimeBelow, hP]
    exact Finset.mem_map.mpr ⟨⟨P.asIdeal, P.isPrime, hlie⟩, Finset.mem_univ _, rfl⟩

lemma primesAbove_card_le : (primesAbove K p).card ≤ Module.finrank ℚ K := by
  classical
  rw [primesAbove, Finset.card_map, Finset.card_univ]
  calc
    Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) =
        (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← IsDedekindDomain.coe_primesOverFinset (primeSpan_ne_bot p) (𝓞 K), Set.ncard_coe_finset]
    _ ≤ Module.finrank ℚ K :=
      TauCeti.NumberField.card_primesOverFinset_le_finrank (primeSpan_ne_bot p)

/-- The sum of residue degrees is at most the field degree, including ramification. -/
lemma primesAbove_sum_inertiaDeg_le :
    ∑ P ∈ primesAbove K p, P.asIdeal.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  classical
  rw [primesAbove, Finset.sum_map]
  change (∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.1.inertiaDeg ℤ) ≤ _
  calc
    _ ≤ ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro P _
      exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos P.1 ℤ)
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank _ _
    _ = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K

lemma primeBelow_eq_of_absNorm_dvd_pow (P : HeightOneSpectrum (𝓞 K)) {k : ℕ}
    (h : Ideal.absNorm P.asIdeal ∣ p ^ k) : TauCeti.rationalPrimeBelow P = p := by
  have hpos : 0 < P.asIdeal.inertiaDeg ℤ := by
    let := P.isPrime
    exact Ideal.inertiaDeg_pos P.asIdeal ℤ
  have hdvd : TauCeti.rationalPrimeBelow P ∣ p ^ k := by
    apply dvd_trans _ h
    rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow]
    exact dvd_pow_self _ hpos.ne'
  exact (Nat.prime_dvd_prime_iff_eq (TauCeti.prime_rationalPrimeBelow P) Fact.out).mp
    ((TauCeti.prime_rationalPrimeBelow P).dvd_of_dvd_pow hdvd)

lemma supported_normFiber_prime_pow (A : (Ideal (𝓞 K))⁰) (k : ℕ)
    (hA : Ideal.absNorm (A : Ideal (𝓞 K)) = p ^ k) :
    Ideal.IsPrimeTo (A : Ideal (𝓞 K)) (primesAbove K p : Set (HeightOneSpectrum (𝓞 K)))ᶜ := by
  rw [Ideal.isPrimeTo_iff]
  refine ⟨nonZeroDivisors.coe_ne_zero A, fun P hP hPA => hP ?_⟩
  apply (mem_primesAbove K p P).mpr
  apply primeBelow_eq_of_absNorm_dvd_pow K p P
  rw [← hA]
  exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPA)

lemma normCoeff_supportedPart_prime_pow (a : TauCeti.IdealArithmeticFunction K) (k : ℕ) :
    TauCeti.normCoeff K (a.supportedPart (primesAbove K p)) (p ^ k) =
      TauCeti.normCoeff K a (p ^ k) := by
  rw [TauCeti.normCoeff_eq_sum_normFiber, TauCeti.normCoeff_eq_sum_normFiber]
  apply Finset.sum_congr rfl
  intro A hA
  exact TauCeti.IdealArithmeticFunction.supportedPart_apply_of_isPrimeTo_compl
    (supported_normFiber_prime_pow K p A k ((TauCeti.mem_normFiber K).mp hA))

/-- The rational-prime inverse polynomial, over the reals. -/
noncomputable def idealInversePolynomial : ℝ[X] :=
  ∏ P ∈ primesAbove K p, (1 - X ^ P.asIdeal.inertiaDeg ℤ)

lemma localPowerSeries_moebius (P : HeightOneSpectrum (𝓞 K)) :
    TauCeti.IdealArithmeticFunction.localPowerSeries
      (TauCeti.IdealArithmeticFunction.moebius : TauCeti.IdealArithmeticFunction K) P =
      1 - PowerSeries.X := by
  ext k
  rw [TauCeti.IdealArithmeticFunction.coeff_localPowerSeries]
  change TauCeti.IdealArithmeticFunction.moebius
    ((⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ : (Ideal (𝓞 K))⁰) ^ k) = _
  rcases k with _ | _ | k
  · simp
  · rw [pow_one, TauCeti.IdealArithmeticFunction.moebius_apply_prime P.prime]
    simp
  · rw [TauCeti.IdealArithmeticFunction.moebius_apply_prime_pow P.prime (by omega)]
    simp [PowerSeries.coeff_X]

lemma localArithmeticFactor_moebius_of_mem (P : HeightOneSpectrum (𝓞 K))
    (hP : P ∈ primesAbove K p) :
    TauCeti.IdealArithmeticFunction.localArithmeticFactor
      (TauCeti.IdealArithmeticFunction.moebius : TauCeti.IdealArithmeticFunction K) P =
      ArithmeticFunction.ofPowerSeries p
        ((1 - X ^ P.asIdeal.inertiaDeg ℤ : ℂ[X]) : PowerSeries ℂ) := by
  have hf : P.asIdeal.inertiaDeg ℤ ≠ 0 := by
    let := P.isPrime
    exact (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne'
  rw [TauCeti.IdealArithmeticFunction.localArithmeticFactor, localPowerSeries_moebius,
    TauCeti.absNorm_eq_rationalPrimeBelow_pow, (mem_primesAbove K p P).mp hP,
    ArithmeticFunction.ofPowerSeries_pow p hf]
  congr 1
  rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X_pow hf)]
  simp [PowerSeries.substAlgHom_X]

lemma idealInversePolynomial_complex_factorization :
    (∏ P ∈ primesAbove K p,
      TauCeti.IdealArithmeticFunction.localArithmeticFactor
        (TauCeti.IdealArithmeticFunction.moebius : TauCeti.IdealArithmeticFunction K) P) =
      ArithmeticFunction.ofPowerSeries p
        ((Polynomial.map Complex.ofRealHom (idealInversePolynomial K p) : ℂ[X]) :
          PowerSeries ℂ) := by
  classical
  rw [idealInversePolynomial, Polynomial.map_prod,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro P hP
  rw [localArithmeticFactor_moebius_of_mem K p P hP]
  simp

/-- The complete local inverse identity, coefficient by coefficient. -/
theorem idealCoeffInv_prime_pow_eq_coeff (k : ℕ) :
    idealCoeffInv K (p ^ k) = (idealInversePolynomial K p).coeff k := by
  apply Complex.ofReal_injective
  calc
    (idealCoeffInv K (p ^ k) : ℂ) =
        TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius (p ^ k) :=
      congrArg (fun a : ArithmeticFunction ℂ => a (p ^ k))
        (complexifyArithmetic_idealCoeffInv K)
    _ = (∏ P ∈ primesAbove K p,
        TauCeti.IdealArithmeticFunction.localArithmeticFactor
          (TauCeti.IdealArithmeticFunction.moebius : TauCeti.IdealArithmeticFunction K) P)
          (p ^ k) := by
      rw [← TauCeti.IdealArithmeticFunction.normCoeff_supportedPart
        TauCeti.IdealArithmeticFunction.isMultiplicative_moebius,
        normCoeff_supportedPart_prime_pow]
    _ = _ := by
      rw [idealInversePolynomial_complex_factorization,
        ArithmeticFunction.ofPowerSeries_apply_pow (Fact.out : p.Prime).one_lt]
      simp

/-- A coefficient bound for any finite product of binomials. -/
lemma abs_coeff_prod_one_sub_X_pow_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) (k : ℕ) :
    |(∏ i ∈ S, (1 - X ^ d i : ℝ[X])).coeff k| ≤ (2 : ℝ) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
      split_ifs <;> norm_num
  | insert i S hi ih =>
      rw [Finset.prod_insert hi, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul',
        Finset.card_insert_of_notMem hi, pow_succ]
      apply (abs_sub _ _).trans
      have h : |if d i ≤ k then (∏ a ∈ S, (1 - X ^ d a : ℝ[X])).coeff (k - d i)
          else 0| ≤ (2 : ℝ) ^ S.card := by
        split_ifs
        · exact ih _
        · simp
      nlinarith [ih k]

lemma idealInversePolynomial_natDegree_le :
    (idealInversePolynomial K p).natDegree ≤ Module.finrank ℚ K := by
  apply (Polynomial.natDegree_prod_le (primesAbove K p)
    (fun P => (1 - X ^ P.asIdeal.inertiaDeg ℤ : ℝ[X]))).trans
  apply le_trans _ (primesAbove_sum_inertiaDeg_le K p)
  apply Finset.sum_le_sum
  intro P _
  simpa using Polynomial.natDegree_sub_le (1 : ℝ[X]) (X ^ P.asIdeal.inertiaDeg ℤ)

/-- The local inverse is a polynomial of degree at most `[K : ℚ]`. -/
theorem idealCoeffInv_prime_pow_eq_zero (k : ℕ) (hk : Module.finrank ℚ K < k) :
    idealCoeffInv K (p ^ k) = 0 := by
  rw [idealCoeffInv_prime_pow_eq_coeff]
  exact coeff_eq_zero_of_natDegree_lt ((idealInversePolynomial_natDegree_le K p).trans_lt hk)

/-- Uniform in both the rational prime and the exponent, including ramified primes. -/
theorem idealCoeffInv_prime_pow_abs_le (k : ℕ) :
    |idealCoeffInv K (p ^ k)| ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
  rw [idealCoeffInv_prime_pow_eq_coeff]
  exact (abs_coeff_prod_one_sub_X_pow_le (primesAbove K p)
    (fun P => P.asIdeal.inertiaDeg ℤ) k).trans
      (pow_le_pow_right₀ (by norm_num) (primesAbove_card_le K p))

/-- Evaluation of the inverse series is finite, at every real argument. -/
theorem hasSum_idealCoeffInv_prime_pow (x : ℝ) :
    HasSum (fun k : ℕ => idealCoeffInv K (p ^ k) * x ^ k)
      ((idealInversePolynomial K p).eval x) := by
  simp_rw [idealCoeffInv_prime_pow_eq_coeff]
  rw [Polynomial.eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
    simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk), zero_mul]

/-- The inverse local sum is exactly the finite Euler polynomial at `1/p`. -/
theorem hasSum_idealCoeffInv_prime_pow_div :
    HasSum (fun k : ℕ => idealCoeffInv K (p ^ k) / (p : ℝ) ^ k)
      (∏ P ∈ primesAbove K p, (1 - (p : ℝ)⁻¹ ^ P.asIdeal.inertiaDeg ℤ)) := by
  simpa [idealInversePolynomial, Polynomial.eval_prod, div_eq_mul_inv, inv_pow] using
    hasSum_idealCoeffInv_prime_pow K p (p : ℝ)⁻¹

theorem summable_norm_idealCoeffInv_prime_pow_div :
    Summable (fun k : ℕ => ‖idealCoeffInv K (p ^ k) / (p : ℝ) ^ k‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range (Module.finrank ℚ K + 1))
  intro k hk
  rw [idealCoeffInv_prime_pow_eq_zero K p k (by
    simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk)]
  simp

lemma idealInversePolynomial_eval_inv_pos :
    0 < (idealInversePolynomial K p).eval (p : ℝ)⁻¹ := by
  rw [idealInversePolynomial, Polynomial.eval_prod]
  apply Finset.prod_pos
  intro P _
  simp only [eval_sub, eval_one, eval_pow, eval_X, sub_pos]
  have hpos : 0 < P.asIdeal.inertiaDeg ℤ := by
    let := P.isPrime
    exact Ideal.inertiaDeg_pos P.asIdeal ℤ
  exact pow_lt_one₀ (inv_nonneg.mpr (Nat.cast_nonneg p))
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)) hpos.ne'

/-- Strict local positivity, at every prime, not merely the good primes. -/
theorem tsum_idealCoeffInv_prime_pow_div_pos :
    0 < ∑' k : ℕ, idealCoeffInv K (p ^ k) / (p : ℝ) ^ k := by
  have h := (hasSum_idealCoeffInv_prime_pow K p (p : ℝ)⁻¹).tsum_eq
  simp only [inv_pow, ← div_eq_mul_inv] at h
  rw [h]
  exact idealInversePolynomial_eval_inv_pos K p

end RootMean975
