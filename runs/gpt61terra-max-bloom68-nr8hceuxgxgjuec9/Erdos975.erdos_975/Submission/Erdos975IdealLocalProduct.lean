import Submission.Erdos975ConductorFinite

/-!
# Local inverse factors of the ideal norm coefficients

For a rational prime we isolate the finite set of prime ideals above it, and
relate the local coefficients of the ideal Dirichlet inverse to a finite
product.  All results are coefficientwise; analytic consequences are proved
separately.
-/

open Polynomial Filter Finset
open IsDedekindDomain NumberField
open scoped NumberField nonZeroDivisors

namespace Erdos975IdealLocalProduct

open Erdos975SourceAudit

/-- A coefficient of a product of binomials `1 - X^e` is bounded in
absolute value by the number of subsets of the indexing set. -/
theorem coeff_prod_one_sub_X_pow_bound {ι : Type*} (s : Finset ι)
    (e : ι → ℕ) (k : ℕ) :
    ‖(∏ i ∈ s, (1 - X ^ e i : ℝ[X])).coeff k‖ ≤ (2 : ℝ) ^ s.card := by
  classical
  have hsum : (∏ i ∈ s, (1 - X ^ e i : ℝ[X])) =
      ∑ t ∈ s.powerset, ∏ i ∈ t, (-(X ^ e i) : ℝ[X]) := by
    simpa only [sub_eq_add_neg] using
      (Finset.prod_one_add (f := fun i ↦ (-(X ^ e i) : ℝ[X])) s)
  have hterm (t : Finset ι) : ‖(∏ i ∈ t, (-(X ^ e i) : ℝ[X])).coeff k‖ ≤ 1 := by
    rw [Finset.prod_neg, Finset.prod_pow_eq_pow_sum]
    have hc : (-1 : ℝ[X]) ^ t.card = C ((-1 : ℝ) ^ t.card) := by
      rw [map_pow]
      simp
    rw [hc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp [norm_mul, norm_pow]
  rw [hsum, Polynomial.finset_sum_coeff]
  calc
    ‖∑ t ∈ s.powerset, (∏ i ∈ t, (-(X ^ e i) : ℝ[X])).coeff k‖ ≤
        ∑ _t ∈ s.powerset, (1 : ℝ) := norm_sum_le_of_le _ (fun t _ ↦ hterm t)
    _ = (2 : ℝ) ^ s.card := by simp

variable (K : Type*) [Field K] [NumberField K]

section Prime

variable (p : ℕ) [Fact p.Prime]

lemma prime_span_ne_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot, Int.natCast_eq_zero]
  exact (Fact.out : p.Prime).ne_zero

/-- The prime ideals of the ring of integers lying above `(p)`, as a finite
set of height-one primes. -/
noncomputable def primesAbove : Finset (HeightOneSpectrum (𝓞 K)) :=
  ((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).finite_toSet.preimage
    HeightOneSpectrum.asIdeal_injective.injOn).toFinset

lemma mem_primesAbove (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ primesAbove K p ↔ P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  classical
  rw [primesAbove, Set.Finite.mem_toFinset]
  change P.asIdeal ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) ↔ _
  rw [IsDedekindDomain.mem_primesOverFinset_iff (prime_span_ne_bot p) (𝓞 K)]
  exact and_iff_right P.isPrime

/-- There are at most `[K : ℚ]` primes over any rational prime. -/
theorem card_primesAbove_le_finrank :
    (primesAbove K p).card ≤ Module.finrank ℚ K := by
  classical
  apply le_trans (Finset.card_le_card_of_injOn (fun P : HeightOneSpectrum (𝓞 K) ↦ P.asIdeal)
    (fun P hP ↦ ?_) (fun P _ Q _ h ↦ HeightOneSpectrum.ext h))
    (Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K (prime_span_ne_bot p))
  exact (IsDedekindDomain.mem_primesOverFinset_iff (prime_span_ne_bot p) (𝓞 K)).mpr
    ⟨P.isPrime, (mem_primesAbove K p P).mp hP⟩

/-- A prime ideal whose norm divides a power of `p` lies over `p`. -/
theorem mem_primesAbove_of_absNorm_dvd_pow (P : HeightOneSpectrum (𝓞 K))
    (k : ℕ) (hP : Ideal.absNorm P.asIdeal ∣ p ^ k) : P ∈ primesAbove K p := by
  letI : NeZero P.asIdeal := ⟨P.ne_bot⟩
  have hprime := Nat.absNorm_under_prime P.asIdeal
  have hdvd : Ideal.absNorm (Ideal.under ℤ P.asIdeal) ∣ p ^ k :=
    (Int.absNorm_under_dvd_absNorm P.asIdeal).trans hP
  have heq : Ideal.absNorm (Ideal.under ℤ P.asIdeal) = p := by
    have h := hprime.dvd_of_dvd_pow hdvd
    exact ((Fact.out : p.Prime).dvd_iff_eq hprime.ne_one).mp h |>.symm
  apply (mem_primesAbove K p P).mpr
  have h := Int.liesOver_span_absNorm P.asIdeal
  simpa only [heq] using h

lemma absNorm_eq_pow (P : HeightOneSpectrum (𝓞 K)) (hP : P ∈ primesAbove K p) :
    Ideal.absNorm P.asIdeal = p ^ P.asIdeal.inertiaDeg ℤ := by
  letI : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := (mem_primesAbove K p P).mp hP
  exact (Ideal.pow_inertiaDeg p P.asIdeal).symm

lemma inertiaDeg_ne_zero (P : HeightOneSpectrum (𝓞 K)) : P.asIdeal.inertiaDeg ℤ ≠ 0 :=
  (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne'

/-- Restricting to the prime ideals above `p` does not change any coefficient
at a power of `p`. -/
theorem normCoeff_supportedAbove_pow (g : TauCeti.IdealArithmeticFunction K) (k : ℕ) :
    TauCeti.normCoeff K
        (TauCeti.IdealArithmeticFunction.supportedPart g (primesAbove K p : Set _)) (p ^ k) =
      TauCeti.normCoeff K g (p ^ k) := by
  classical
  rw [TauCeti.normCoeff_eq_sum_normFiber, TauCeti.normCoeff_eq_sum_normFiber]
  apply Finset.sum_congr rfl
  intro A hA
  apply TauCeti.IdealArithmeticFunction.supportedPart_apply_of_isPrimeTo_compl
  rw [Ideal.isPrimeTo_iff]
  refine ⟨nonZeroDivisors.coe_ne_zero A, ?_⟩
  intro P hP hPdvd
  apply hP
  have hnorm : Ideal.absNorm P.asIdeal ∣ Ideal.absNorm (A : Ideal (𝓞 K)) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPdvd)
  rw [(TauCeti.mem_normFiber K).mp hA] at hnorm
  exact mem_primesAbove_of_absNorm_dvd_pow K p P k hnorm

/-- The formal Möbius series at a prime ideal is `1 - X`. -/
theorem localPowerSeries_moebius (P : HeightOneSpectrum (𝓞 K)) :
    TauCeti.IdealArithmeticFunction.localPowerSeries
      (TauCeti.IdealArithmeticFunction.moebius : TauCeti.IdealArithmeticFunction K) P =
        (1 - PowerSeries.X : PowerSeries ℂ) := by
  apply PowerSeries.ext
  intro n
  rw [TauCeti.IdealArithmeticFunction.coeff_localPowerSeries, map_sub,
    PowerSeries.coeff_one, PowerSeries.coeff_X]
  cases n with
  | zero =>
      have hzero : (⟨P.asIdeal ^ 0, mem_nonZeroDivisors_of_ne_zero
          (pow_ne_zero 0 P.ne_bot)⟩ : (Ideal (𝓞 K))⁰) = 1 := Subtype.ext (by simp)
      simp only [hzero, TauCeti.IdealArithmeticFunction.moebius_one, if_true,
        zero_ne_one, if_false, sub_zero]
  | succ n =>
      cases n with
      | zero =>
          simpa using TauCeti.IdealArithmeticFunction.moebius_apply_prime
            (A := ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) P.prime
      | succ n =>
          have h := TauCeti.IdealArithmeticFunction.moebius_apply_prime_pow
            (A := ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) P.prime
            (n := n + 2) (by omega)
          simpa [show n.succ.succ = n + 2 by omega] using h

/-- The inverse local polynomial in a coefficient ring. -/
noncomputable def localPolynomial (R : Type*) [CommRing R] : R[X] :=
  ∏ P ∈ primesAbove K p, (1 - X ^ P.asIdeal.inertiaDeg ℤ)

lemma localArithmeticFactor_moebius (P : HeightOneSpectrum (𝓞 K))
    (hP : P ∈ primesAbove K p) :
    TauCeti.IdealArithmeticFunction.localArithmeticFactor
      (TauCeti.IdealArithmeticFunction.moebius : TauCeti.IdealArithmeticFunction K) P =
    ArithmeticFunction.ofPowerSeries p
      (((1 - X ^ P.asIdeal.inertiaDeg ℤ : ℂ[X]) : PowerSeries ℂ)) := by
  have hn := inertiaDeg_ne_zero K P
  rw [TauCeti.IdealArithmeticFunction.localArithmeticFactor_def,
    localPowerSeries_moebius K P, absNorm_eq_pow K p P hP,
    ArithmeticFunction.ofPowerSeries_pow p hn]
  congr 1
  rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X_pow hn), map_sub, map_one,
    PowerSeries.substAlgHom_X]
  simp

/-- Each inverse prime-power coefficient is a coefficient of the finite
Euler polynomial `∏_{P | p} (1 - X ^ f(P/p))`. -/
theorem idealInverse_prime_power_eq_coeff (k : ℕ) :
    idealInverse K (p ^ k) = (localPolynomial K p ℝ).coeff k := by
  classical
  have hfac : TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius (p ^ k) =
      ((ArithmeticFunction.ofPowerSeries p)
        (((localPolynomial K p ℂ : ℂ[X]) : PowerSeries ℂ))) (p ^ k) := by
    rw [← normCoeff_supportedAbove_pow K p _ k,
      TauCeti.IdealArithmeticFunction.normCoeff_supportedPart
        TauCeti.IdealArithmeticFunction.isMultiplicative_moebius]
    have hps : ((localPolynomial K p ℂ : ℂ[X]) : PowerSeries ℂ) =
        ∏ P ∈ primesAbove K p,
          (((1 - X ^ P.asIdeal.inertiaDeg ℤ : ℂ[X]) : PowerSeries ℂ)) := by
      change Polynomial.coeToPowerSeries.ringHom
        (∏ P ∈ primesAbove K p, (1 - X ^ P.asIdeal.inertiaDeg ℤ : ℂ[X])) = _
      exact map_prod Polynomial.coeToPowerSeries.ringHom _ _
    rw [hps, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro P hP
    exact localArithmeticFactor_moebius K p P hP
  have hcoeff : TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius (p ^ k) =
      (localPolynomial K p ℂ).coeff k := by
    rw [hfac, ArithmeticFunction.ofPowerSeries_apply_pow (Fact.out : p.Prime).one_lt,
      Polynomial.coeff_coe]
  have hmap : (localPolynomial K p ℝ).map Complex.ofRealHom = localPolynomial K p ℂ := by
    simp [localPolynomial, Polynomial.map_prod]
  rw [← hmap, Polynomial.coeff_map] at hcoeff
  have hinv := congrArg (fun F : ArithmeticFunction ℂ ↦ F (p ^ k))
    (inverse_eq_normCoeff_moebius K)
  change ((idealInverse K (p ^ k) : ℝ) : ℂ) = _ at hinv
  rw [hcoeff] at hinv
  apply Complex.ofReal_injective
  simpa only [Complex.ofRealHom_eq_coe] using hinv

/-- The inverse ideal coefficients are uniformly bounded at every prime
power, independently of both the rational prime and exponent. -/
theorem idealInverse_prime_power_bound (k : ℕ) :
    ‖idealInverse K (p ^ k)‖ ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
  rw [idealInverse_prime_power_eq_coeff K p k, localPolynomial]
  exact (coeff_prod_one_sub_X_pow_bound _ _ _).trans
    (pow_le_pow_right₀ (by norm_num) (card_primesAbove_le_finrank K p))

/-- The polynomial describing the inverse local factor has finite degree. -/
theorem localPolynomial_degree_le :
    (localPolynomial K p ℝ).natDegree ≤
      ∑ P ∈ primesAbove K p, P.asIdeal.inertiaDeg ℤ := by
  rw [localPolynomial]
  calc
    (∏ P ∈ primesAbove K p, (1 - X ^ P.asIdeal.inertiaDeg ℤ : ℝ[X])).natDegree ≤
        ∑ P ∈ primesAbove K p,
          (1 - X ^ P.asIdeal.inertiaDeg ℤ : ℝ[X]).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ P ∈ primesAbove K p, P.asIdeal.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro P hP
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

/-- The sum of the residue degrees above `p` is at most the field degree. -/
theorem sum_inertiaDeg_le_finrank :
    (∑ P ∈ primesAbove K p, P.asIdeal.inertiaDeg ℤ) ≤ Module.finrank ℚ K := by
  classical
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hsum : (∑ P ∈ primesAbove K p,
      P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ) =
      ∑ Q : J.primesOver (𝓞 K),
        Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := by
    refine Finset.sum_bij (fun P hP ↦
      (⟨P.asIdeal, ⟨P.isPrime, (mem_primesAbove K p P).mp hP⟩⟩ : J.primesOver (𝓞 K)))
      (fun P hP ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro P hP Q hQ hPQ
      exact HeightOneSpectrum.ext (congrArg Subtype.val hPQ)
    · intro Q hQ
      haveI : Q.1.LiesOver J := Q.2.2
      have hne : Q.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (prime_span_ne_bot p) Q.1
      let P : HeightOneSpectrum (𝓞 K) := ⟨Q.1, Q.2.1, hne⟩
      refine ⟨P, (mem_primesAbove K p P).mpr Q.2.2, ?_⟩
      exact Subtype.ext rfl
    · intro P hP
      rfl
  calc
    (∑ P ∈ primesAbove K p, P.asIdeal.inertiaDeg ℤ) ≤
        ∑ P ∈ primesAbove K p, P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro P hP
      exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos P.asIdeal ℤ)
    _ = Module.finrank ℚ K := by
      rw [hsum, Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]

/-- The inverse Euler polynomial has degree at most the field degree,
uniformly in the rational prime. -/
theorem localPolynomial_degree_le_finrank :
    (localPolynomial K p ℝ).natDegree ≤ Module.finrank ℚ K :=
  (localPolynomial_degree_le K p).trans (sum_inertiaDeg_le_finrank K p)

/-- Each local inverse series has finite support in the exponent. -/
theorem idealInverse_prime_power_eq_zero_of_degree_lt (k : ℕ)
    (hk : (localPolynomial K p ℝ).natDegree < k) :
    idealInverse K (p ^ k) = 0 := by
  rw [idealInverse_prime_power_eq_coeff K p k]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hk

/-- All inverse coefficients beyond the field degree vanish, for every
rational prime. -/
theorem idealInverse_prime_power_eq_zero_of_finrank_lt (k : ℕ)
    (hk : Module.finrank ℚ K < k) : idealInverse K (p ^ k) = 0 :=
  idealInverse_prime_power_eq_zero_of_degree_lt K p k
    (lt_of_le_of_lt (localPolynomial_degree_le_finrank K p) hk)

/-- Evaluation of the finite inverse polynomial is strictly positive on
`[0,1)`. -/
theorem localPolynomial_eval_pos (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < (localPolynomial K p ℝ).eval t := by
  rw [localPolynomial, Polynomial.eval_prod]
  apply Finset.prod_pos
  intro P hP
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  exact sub_pos.mpr (pow_lt_one₀ ht0 ht1 (inertiaDeg_ne_zero K P))

/-- The (finite) local Dirichlet series of the ideal inverse is exactly the
positive product of its prime-ideal factors. -/
theorem idealInverse_local_tsum_eq :
    (∑' k : ℕ, idealInverse K (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
      ∏ P ∈ primesAbove K p, (1 - ((p : ℝ)⁻¹) ^ P.asIdeal.inertiaDeg ℤ) := by
  have heval : (∑' k : ℕ, idealInverse K (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
      (localPolynomial K p ℝ).eval ((p : ℝ)⁻¹) := by
    have hrewrite : (∑' k : ℕ, idealInverse K (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
        ∑' k : ℕ, (localPolynomial K p ℝ).coeff k * ((p : ℝ)⁻¹) ^ k := by
      apply tsum_congr
      intro k
      rw [idealInverse_prime_power_eq_coeff K p k]
      simp [Nat.cast_pow, div_eq_mul_inv, inv_pow]
    rw [hrewrite, Polynomial.eval_eq_sum_range]
    apply tsum_eq_sum
    intro k hk
    have hdeg : (localPolynomial K p ℝ).natDegree < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
  rw [heval, localPolynomial, Polynomial.eval_prod]
  simp

/-- The ideal inverse has a strictly positive local factor at every
rational prime. -/
theorem idealInverse_local_tsum_pos :
    0 < ∑' k : ℕ, idealInverse K (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
  rw [idealInverse_local_tsum_eq]
  apply Finset.prod_pos
  intro P hP
  apply sub_pos.mpr
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact pow_lt_one₀ (inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one hp)))
    (inv_lt_one_of_one_lt₀ hp) (inertiaDeg_ne_zero K P)

end Prime

#print axioms localPowerSeries_moebius
#print axioms idealInverse_prime_power_eq_coeff
#print axioms idealInverse_prime_power_bound
#print axioms idealInverse_prime_power_eq_zero_of_finrank_lt
#print axioms idealInverse_local_tsum_eq
#print axioms idealInverse_local_tsum_pos
#print axioms card_primesAbove_le_finrank
#print axioms normCoeff_supportedAbove_pow

end Erdos975IdealLocalProduct
