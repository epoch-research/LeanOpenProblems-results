import Submission.IdealEulerCorrection
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The finite local inverse of ideal counting

Removing the multiples of each prime ideal gives the finite reciprocal Euler
factor of the Dedekind ideal coefficients.
-/

noncomputable section

open Finset ArithmeticFunction Ideal NumberField
open scoped nonZeroDivisors

namespace Erdos975.EulerCorrection

/-- A Dirichlet monomial at a positive index. -/
def delta (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = d ∧ d ≠ 0 then 1 else 0, by simp [eq_comm]⟩

@[simp] theorem delta_apply (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
    delta d n = if n = d then 1 else 0 := by simp [delta, hd]

theorem delta_mul_apply (d : ℕ) (hd : d ≠ 0) (a : ArithmeticFunction ℝ) (n : ℕ) :
    (delta d * a) n = if d ∣ n then a (n / d) else 0 := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => delta d x * a y)]
  simp only [delta_apply d hd, ite_mul, one_mul, zero_mul, sum_ite_eq', Nat.mem_divisors]
  simp [hn]

/-- The formal local series, with no convergence requirement. -/
def primePowerSeries (p : ℕ) (hp : p.Prime) :
    ArithmeticFunction ℝ →+* PowerSeries ℝ where
  toFun a := PowerSeries.mk (fun k => a (p ^ k))
  map_zero' := by ext k; simp
  map_one' := by
    ext k
    have h : (p ^ k = 1) ↔ k = 0 := by
      constructor
      · intro heq
        exact Nat.pow_right_injective hp.one_lt (heq.trans (pow_zero p).symm)
      · rintro rfl; simp
    simp only [PowerSeries.coeff_mk, ArithmeticFunction.one_apply, PowerSeries.coeff_one, h]
  map_add' a b := by ext k; simp
  map_mul' a b := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_apply_prime_pow _ _ hp]
    simp only [PowerSeries.coeff_mk]

@[simp] theorem primePowerSeries_coeff (a : ArithmeticFunction ℝ)
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    PowerSeries.coeff k (primePowerSeries p hp a) = a (p ^ k) := by
  exact PowerSeries.coeff_mk k (fun k => a (p ^ k))

theorem primePowerSeries_delta {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primePowerSeries p hp (delta (p ^ e)) =
      (PowerSeries.X : PowerSeries ℝ) ^ e := by
  ext k
  simp only [primePowerSeries_coeff, delta_apply _ (pow_ne_zero _ hp.ne_zero), PowerSeries.coeff_X_pow,
    (Nat.pow_right_injective hp.one_lt).eq_iff]

/-- A coefficient of a product of `r` binomials `1-X^e` has absolute value at most `2^r`. -/
theorem abs_coeff_prod_one_sub_X_pow_le {ι : Type*} (S : Finset ι) (e : ι → ℕ) (k : ℕ) :
    |(∏ i ∈ S, (1 - Polynomial.X ^ e i : Polynomial ℝ)).coeff k| ≤ (2 : ℝ) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp only [prod_empty, Polynomial.coeff_one, card_empty, pow_zero]; split_ifs <;> norm_num
  | @insert i S hi ih =>
      rw [prod_insert hi, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      have hbound : |(if e i ≤ k then
          (∏ j ∈ S, (1 - Polynomial.X ^ e j : Polynomial ℝ)).coeff (k - e i) else 0)| ≤
          (2 : ℝ) ^ S.card := by
        split_ifs
        · exact ih _
        · simpa only [abs_zero] using (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) S.card)
      calc
        _ ≤ |(∏ j ∈ S, (1 - Polynomial.X ^ e j : Polynomial ℝ)).coeff k| +
            |(if e i ≤ k then (∏ j ∈ S,
              (1 - Polynomial.X ^ e j : Polynomial ℝ)).coeff (k - e i) else 0)| := abs_sub _ _
        _ ≤ (2 : ℝ) ^ S.card + (2 : ℝ) ^ S.card := add_le_add (ih k) hbound
        _ = (2 : ℝ) ^ (insert i S).card := by rw [card_insert_of_notMem hi, pow_succ]; ring

end Erdos975.EulerCorrection

namespace Erdos975.PolynomialRootMean

open EulerCorrection

variable (K : Type*) [Field K] [NumberField K]

/-- Ideals in a norm fiber not divisible by any prime in `S`. -/
def AvoidingIdeals (S : Finset (Ideal (𝓞 K))) (n : ℕ) :=
  {I : Ideal (𝓞 K) // absNorm I = n ∧ ∀ P ∈ S, ¬ P ∣ I}

instance avoidingIdeals_finite (S : Finset (Ideal (𝓞 K))) (n : ℕ) :
    Finite (AvoidingIdeals K S n) := by
  let : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  exact Finite.of_injective
    (fun I : AvoidingIdeals K S n => (⟨I.1, I.2.1⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
    (fun I J h => Subtype.ext
      (congrArg (fun I : {I : Ideal (𝓞 K) // absNorm I = n} => I.1) h))

/-- Ideal coefficients after excluding a finite set of prime divisors. -/
def avoidingCoefficients (S : Finset (Ideal (𝓞 K))) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (Nat.card (AvoidingIdeals K S n) : ℝ), by simp⟩

@[simp] theorem avoidingCoefficients_apply (S : Finset (Ideal (𝓞 K)))
    {n : ℕ} (hn : n ≠ 0) :
    avoidingCoefficients K S n = (Nat.card (AvoidingIdeals K S n) : ℝ) := by
  simp [avoidingCoefficients, hn]

@[simp] theorem avoidingCoefficients_empty : avoidingCoefficients K ∅ = idealCoefficients K := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [avoidingCoefficients_apply K ∅ hn,
    idealCoefficients_apply_pos K (Nat.pos_of_ne_zero hn)]
  congr 1
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun I => by simp)

/-- Distinct prime ideals do not divide one another. -/
theorem primeIdeal_not_dvd_of_ne {P Q : Ideal (𝓞 K)}
    (hP : Prime P) (hQ : Prime Q) (hPQ : P ≠ Q) : ¬ P ∣ Q := by
  intro h
  have hQmax := (Ideal.isPrime_of_prime hQ).isMaximal hQ.ne_zero
  exact hPQ (hQmax.eq_of_le (Ideal.isPrime_of_prime hP).ne_top
    (Ideal.dvd_iff_le.mp h)).symm

/-- Multiplication by a prime ideal identifies the divisible part of a norm fiber. -/
def avoidingDivisibleEquiv (S : Finset (Ideal (𝓞 K))) (P : Ideal (𝓞 K))
    (hP : Prime P) (hS : ∀ Q ∈ S, Prime Q) (hPS : P ∉ S)
    {n : ℕ} (hdiv : absNorm P ∣ n) :
    AvoidingIdeals K S (n / absNorm P) ≃ {I : AvoidingIdeals K S n // P ∣ I.1} := by
  classical
  have hnot (Q : Ideal (𝓞 K)) (hQ : Q ∈ S) : ¬ Q ∣ P :=
    primeIdeal_not_dvd_of_ne K (hS Q hQ) hP (by rintro rfl; exact hPS hQ)
  have hN : absNorm P ≠ 0 := by
    exact fun h => hP.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  let φ : AvoidingIdeals K S (n / absNorm P) → {I : AvoidingIdeals K S n // P ∣ I.1} :=
    fun J => ⟨⟨P * J.1, by
      constructor
      · rw [map_mul, J.2.1, Nat.mul_div_cancel' hdiv]
      · intro Q hQ hQdiv
        rcases (hS Q hQ).dvd_mul.mp hQdiv with hQP | hQJ
        · exact hnot Q hQ hQP
        · exact J.2.2 Q hQ hQJ⟩, dvd_mul_right _ _⟩
  apply Equiv.ofBijective φ
  constructor
  · intro I J h
    apply Subtype.ext
    apply mul_left_cancel₀ hP.ne_zero
    exact congrArg (fun t : {I : AvoidingIdeals K S n // P ∣ I.1} => t.1.1) h
  · intro I
    obtain ⟨J, hJ⟩ := I.2
    have hnorm : absNorm P * absNorm J = n := by
      rw [← map_mul, ← hJ]
      exact I.1.2.1
    have hJnorm : absNorm J = n / absNorm P := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hN)
      rw [Nat.mul_div_cancel' hdiv]
      exact hnorm
    have havoid : ∀ Q ∈ S, ¬ Q ∣ J := by
      intro Q hQ hQJ
      apply I.1.2.2 Q hQ
      rw [hJ]
      exact dvd_mul_of_dvd_right hQJ _
    exact ⟨⟨J, hJnorm, havoid⟩, Subtype.ext (Subtype.ext hJ.symm)⟩

/-- Partition a norm fiber into ideals divisible and not divisible by `P`. -/
theorem card_avoiding_insert (S : Finset (Ideal (𝓞 K))) (P : Ideal (𝓞 K))
    (hP : Prime P) (hS : ∀ Q ∈ S, Prime Q) (hPS : P ∉ S) (n : ℕ) :
    Nat.card (AvoidingIdeals K S n) = Nat.card (AvoidingIdeals K (insert P S) n) +
      if absNorm P ∣ n then Nat.card (AvoidingIdeals K S (n / absNorm P)) else 0 := by
  classical
  have hnot : {I : AvoidingIdeals K S n // ¬ P ∣ I.1} ≃
      AvoidingIdeals K (insert P S) n :=
    { toFun := fun I => ⟨I.1.1, I.1.2.1, by
        intro Q hQ
        rcases mem_insert.mp hQ with rfl | hQ
        · exact I.2
        · exact I.1.2.2 Q hQ⟩
      invFun := fun I => ⟨⟨I.1, I.2.1, fun Q hQ => I.2.2 Q (mem_insert_of_mem hQ)⟩,
        I.2.2 P (mem_insert_self _ _)⟩
      left_inv := fun I => rfl
      right_inv := fun I => rfl }
  have hcard := Nat.card_congr (Equiv.sumCompl (fun I : AvoidingIdeals K S n => P ∣ I.1))
  rw [Nat.card_sum, Nat.card_congr hnot] at hcard
  rw [← hcard, add_comm]
  congr 1
  split_ifs with hd
  · exact (Nat.card_congr (avoidingDivisibleEquiv K S P hP hS hPS hd)).symm
  · let : IsEmpty {I : AvoidingIdeals K S n // P ∣ I.1} :=
      ⟨fun I => hd (I.1.2.1 ▸ map_dvd absNorm I.2)⟩
    simp

/-- Removing one prime divisor multiplies the Dirichlet series by its reciprocal
Euler factor. The proof is an exact finite counting identity. -/
theorem avoidingCoefficients_insert (S : Finset (Ideal (𝓞 K))) (P : Ideal (𝓞 K))
    (hP : Prime P) (hS : ∀ Q ∈ S, Prime Q) (hPS : P ∉ S) :
    avoidingCoefficients K (insert P S) = avoidingCoefficients K S *
      (1 - delta (absNorm P)) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [mul_sub, mul_one]
  change avoidingCoefficients K (insert P S) n = avoidingCoefficients K S n -
    (avoidingCoefficients K S * delta (absNorm P)) n
  rw [mul_comm (avoidingCoefficients K S), delta_mul_apply _
    (fun h => hP.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)),
    avoidingCoefficients_apply K _ hn, avoidingCoefficients_apply K _ hn]
  have hcard := card_avoiding_insert K S P hP hS hPS n
  by_cases hd : absNorm P ∣ n
  · have hdiv0 : n / absNorm P ≠ 0 := by
      intro hz
      have h := Nat.mul_div_cancel' hd
      rw [hz, mul_zero] at h
      exact hn h.symm
    rw [if_pos hd, avoidingCoefficients_apply K _ hdiv0]
    simp only [if_pos hd] at hcard
    exact_mod_cast (show (Nat.card (AvoidingIdeals K (insert P S) n) : ℝ) =
      (Nat.card (AvoidingIdeals K S n) : ℝ) -
        (Nat.card (AvoidingIdeals K S (n / absNorm P)) : ℝ) by
          exact eq_sub_of_add_eq (by exact_mod_cast hcard.symm))
  · rw [if_neg hd, sub_zero]
    simp only [if_neg hd, add_zero] at hcard
    exact_mod_cast hcard.symm

/-- The finite sieve factor associated to a set of prime ideals. -/
def idealSieveFactor (S : Finset (Ideal (𝓞 K))) : ArithmeticFunction ℝ :=
  ∏ P ∈ S, (1 - delta (absNorm P))

/-- Finite exact Euler factor removal. -/
theorem avoidingCoefficients_eq_mul_sieve (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ P ∈ S, Prime P) :
    avoidingCoefficients K S = idealCoefficients K * idealSieveFactor K S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [idealSieveFactor]
  | @insert P S hPS ih =>
      have hP := hS P (mem_insert_self _ _)
      have hS' : ∀ Q ∈ S, Prime Q := fun Q hQ => hS Q (mem_insert_of_mem hQ)
      rw [avoidingCoefficients_insert K S P hP hS' hPS, ih hS']
      simp only [idealSieveFactor, prod_insert hPS]
      ring

/-- The primes above a rational prime. This is finite without assuming the
rational prime is unramified. -/
def primesAbove (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)

theorem intPrimeIdeal_ne_bot {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
  intro h
  exact hp.ne_zero (Int.natCast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))

theorem intPrimeIdeal_isMaximal {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
  ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)).isMaximal (intPrimeIdeal_ne_bot hp)

theorem mem_primesAbove_iff {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) :
    P ∈ primesAbove K p ↔ P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) := by
  let : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := intPrimeIdeal_isMaximal hp
  exact IsDedekindDomain.mem_primesOverFinset_iff (intPrimeIdeal_ne_bot hp) (𝓞 K)

theorem prime_of_mem_primesAbove {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ primesAbove K p) : Prime P := by
  obtain ⟨hPprime, hPover⟩ := (mem_primesAbove_iff K hp P).mp hP
  let : P.IsPrime := hPprime
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hPover
  let : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := intPrimeIdeal_isMaximal hp
  let : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(p : ℤ)})
  exact (Ideal.prime_iff_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int P)).mpr hPprime

theorem norm_mem_primesAbove {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ primesAbove K p) : absNorm P = p ^ P.inertiaDeg ℤ := by
  obtain ⟨hPprime, hPover⟩ := (mem_primesAbove_iff K hp P).mp hP
  let : P.IsPrime := hPprime
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hPover
  exact (Ideal.pow_inertiaDeg p P).symm

theorem inertiaDeg_pos_of_mem_primesAbove {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ primesAbove K p) : 0 < P.inertiaDeg ℤ := by
  let : P.IsPrime := ((mem_primesAbove_iff K hp P).mp hP).1
  exact Ideal.inertiaDeg_pos P ℤ

/-- Once all primes above `p` are excluded, the only ideal of `p`-power norm is
the unit ideal. -/
theorem avoidingCoefficients_primesAbove_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    avoidingCoefficients K (primesAbove K p) (p ^ k) =
      (1 : ArithmeticFunction ℝ) (p ^ k) := by
  classical
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, ArithmeticFunction.one_one]
    rw [avoidingCoefficients_apply K _ one_ne_zero]
    have hone : AvoidingIdeals K (primesAbove K p) 1 ≃ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => ⟨1, by simp, by
          intro P hP hdiv
          exact (prime_of_mem_primesAbove K hp hP).not_isUnit (isUnit_of_dvd_one hdiv)⟩
        left_inv := fun I => Subtype.ext (by
          simpa only [Ideal.one_eq_top] using (Ideal.absNorm_eq_one_iff.mp I.2.1).symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr hone]
    simp
  · rw [avoidingCoefficients_apply K _ (pow_ne_zero _ hp.ne_zero),
      ArithmeticFunction.one_apply_ne (by
        intro h
        exact hk (Nat.pow_right_injective hp.one_lt (h.trans (pow_zero p).symm)))]
    let : IsEmpty (AvoidingIdeals K (primesAbove K p) (p ^ k)) := ⟨fun I => by
      have hdiv : p ∣ absNorm I.1 := by
        rw [I.2.1]
        exact dvd_pow_self p hk
      obtain ⟨P, hPmax, hPunder, hPI⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I.1 hdiv
      have hPover : P.LiesOver (Ideal.span {(p : ℤ)}) :=
        (Ideal.liesOver_iff P _).mpr hPunder.symm
      exact I.2.2 P ((mem_primesAbove_iff K hp P).mpr ⟨hPmax.isPrime, hPover⟩) hPI⟩
    simp

/-- The reciprocal local Euler polynomial of the ideal-counting coefficients. -/
def idealEulerPolynomial (p : ℕ) : Polynomial ℝ :=
  ∏ P ∈ primesAbove K p, (1 - Polynomial.X ^ P.inertiaDeg ℤ)

theorem primePowerSeries_sieve {p : ℕ} (hp : p.Prime) :
    primePowerSeries p hp (idealSieveFactor K (primesAbove K p)) =
      (idealEulerPolynomial K p : PowerSeries ℝ) := by
  classical
  rw [idealSieveFactor, map_prod, idealEulerPolynomial,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  apply prod_congr rfl
  intro P hP
  rw [map_sub, map_one, norm_mem_primesAbove K hp hP, primePowerSeries_delta hp]
  simp

/-- **Finite inverse Euler factor.** The actual Dirichlet inverse at `p^k` is
the coefficient of `∏_{P|p}(1-T^{f_P})`. No good-prime restriction is needed. -/
theorem idealInverse_prime_pow_eq_coeff {p : ℕ} (hp : p.Prime) (k : ℕ) :
    idealInverse K (p ^ k) = (idealEulerPolynomial K p).coeff k := by
  have hremove : primePowerSeries p hp (idealCoefficients K) *
      primePowerSeries p hp (idealSieveFactor K (primesAbove K p)) = 1 := by
    rw [← map_mul, ← avoidingCoefficients_eq_mul_sieve K _
      (fun P hP => prime_of_mem_primesAbove K hp hP)]
    apply PowerSeries.ext
    intro j
    rw [primePowerSeries_coeff, avoidingCoefficients_primesAbove_prime_pow K hp]
    rw [← map_one (primePowerSeries p hp), primePowerSeries_coeff]
  have hinv : primePowerSeries p hp (idealInverse K) *
      primePowerSeries p hp (idealCoefficients K) = 1 := by
    rw [← map_mul, idealInverse_mul_coefficients, map_one]
  have heq : primePowerSeries p hp (idealInverse K) =
      primePowerSeries p hp (idealSieveFactor K (primesAbove K p)) := by
    calc
      _ = primePowerSeries p hp (idealInverse K) *
          (primePowerSeries p hp (idealCoefficients K) *
            primePowerSeries p hp (idealSieveFactor K (primesAbove K p))) := by rw [hremove, mul_one]
      _ = _ := by rw [← mul_assoc, hinv, one_mul]
  have h := congrArg (PowerSeries.coeff k) heq
  rw [primePowerSeries_coeff, primePowerSeries_sieve K hp, Polynomial.coeff_coe] at h
  exact h

/-- The fundamental ramification-inertia identity bounds the sum of residue degrees. -/
theorem sum_inertiaDeg_primesAbove_le {p : ℕ} (hp : p.Prime) :
    (∑ P ∈ primesAbove K p, P.inertiaDeg ℤ) ≤ Module.finrank ℚ K := by
  let : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := intPrimeIdeal_isMaximal hp
  have hsum : (∑ P ∈ primesAbove K p, P.ramificationIdx ℤ * P.inertiaDeg ℤ) =
      Module.finrank ℚ K := by
    rw [Finset.sum_subtype
      (p := fun P : Ideal (𝓞 K) => P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
      (primesAbove K p) (fun P => mem_primesAbove_iff K hp P)]
    simpa only [NumberField.RingOfIntegers.rank] using
      Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [← hsum]
  apply sum_le_sum
  intro P hP
  let : P.IsPrime := ((mem_primesAbove_iff K hp P).mp hP).1
  exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos P ℤ)

/-- At most `[K:ℚ]` prime ideals lie above a rational prime. -/
theorem card_primesAbove_le {p : ℕ} (hp : p.Prime) :
    (primesAbove K p).card ≤ Module.finrank ℚ K := by
  calc
    _ = ∑ P ∈ primesAbove K p, 1 := by simp
    _ ≤ ∑ P ∈ primesAbove K p, P.inertiaDeg ℤ :=
      sum_le_sum (fun P hP => inertiaDeg_pos_of_mem_primesAbove K hp hP)
    _ ≤ _ := sum_inertiaDeg_primesAbove_le K hp

/-- The degree of the reciprocal local Euler polynomial is at most `[K:ℚ]`. -/
theorem idealEulerPolynomial_natDegree_le {p : ℕ} (hp : p.Prime) :
    (idealEulerPolynomial K p).natDegree ≤ Module.finrank ℚ K := by
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  apply le_trans _ (sum_inertiaDeg_primesAbove_le K hp)
  apply sum_le_sum
  intro P hP
  exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

/-- The finite support of the true inverse coefficients is uniform in the rational prime. -/
theorem idealInverse_prime_pow_eq_zero {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hk : Module.finrank ℚ K < k) : idealInverse K (p ^ k) = 0 := by
  rw [idealInverse_prime_pow_eq_coeff K hp]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((idealEulerPolynomial_natDegree_le K hp).trans_lt hk)

/-- A uniform absolute bound for all local inverse coefficients, including degree zero. -/
theorem abs_idealInverse_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |idealInverse K (p ^ k)| ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
  rw [idealInverse_prime_pow_eq_coeff K hp]
  exact (abs_coeff_prod_one_sub_X_pow_le _ _ k).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (card_primesAbove_le K hp))

/-- Absolute convergence of every inverse local factor. -/
theorem summable_abs_idealInverse_local {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => |idealInverse K (p ^ k)| / (p : ℝ) ^ k) :=
  summable_abs_div_prime_pow_of_bounded (fun k => idealInverse K (p ^ k)) hp
    (abs_idealInverse_prime_pow_le K hp)

/-- The local inverse series is evaluation of a finite polynomial. -/
theorem localSeries_idealInverse_eq_eval {p : ℕ} (hp : p.Prime) :
    localSeries (idealInverse K) p = (idealEulerPolynomial K p).eval (1 / (p : ℝ)) := by
  classical
  rw [localSeries]
  simp_rw [idealInverse_prime_pow_eq_coeff K hp]
  rw [tsum_eq_sum (s := (idealEulerPolynomial K p).support) (fun k hk => ?_),
    Polynomial.eval_eq_sum, Polynomial.sum_def]
  · apply sum_congr rfl
    intro k hk
    rw [one_div_pow, mul_one_div]
  · rw [Polynomial.notMem_support_iff.mp hk, zero_div]

/-- Every local inverse Euler factor is strictly positive at `s = 1`. -/
theorem localSeries_idealInverse_pos {p : ℕ} (hp : p.Prime) :
    0 < localSeries (idealInverse K) p := by
  rw [localSeries_idealInverse_eq_eval K hp, idealEulerPolynomial, Polynomial.eval_prod]
  apply prod_pos
  intro P hP
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  apply sub_pos.mpr
  apply pow_lt_one₀ (by positivity)
  · apply (div_lt_one (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mpr
    exact_mod_cast hp.one_lt
  · exact (inertiaDeg_pos_of_mem_primesAbove K hp hP).ne'

end Erdos975.PolynomialRootMean
