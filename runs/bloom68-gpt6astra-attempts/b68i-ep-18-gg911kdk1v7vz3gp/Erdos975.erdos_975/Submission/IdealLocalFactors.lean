/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project

The deletion-of-one-prime argument is a count-only variant of the finite Euler
product argument in TauCeti/NumberTheory/ArithmeticDirichletSeries/EulerProduct.lean
(`supportedPart_insert`). No code or dependencies from that library are needed.
-/
import Submission.IdealArithmetic

/-!
# Finite local denominators for ideal-norm coefficients

For a rational prime `p`, `idealLocalPolynomial K p` is the product of
`1 - X ^ inertiaDeg` over the prime ideals above `p`. The prime-power counting
series is its formal inverse. The proof only counts finite norm fibres:
multiplication by a prime ideal identifies the divisible part of a fibre, and
excluding all primes over `p` leaves just the unit ideal.
-/

open scoped NumberField

namespace Erdos975

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- The (finite) type of prime ideals above the rational ideal `(p)`. -/
abbrev PrimeIdealsOver (p : ℕ) :=
  (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)

noncomputable instance primeIdealsOverFintype (p : ℕ) : Fintype (PrimeIdealsOver K p) :=
  (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (Ideal.span {(p : ℤ)})).fintype

/-- The finite local Euler denominator, with real coefficients. -/
def idealLocalPolynomial (p : ℕ) : Polynomial ℝ :=
  ∏ P : PrimeIdealsOver K p, (1 - Polynomial.X ^ P.1.inertiaDeg ℤ)

/-- The prime-power generating series of the normalized ideal-norm function. -/
def idealLocalSeries (p : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ idealNormArithmetic K (p ^ k)

@[simp] theorem coeff_idealLocalSeries (p k : ℕ) :
    PowerSeries.coeff k (idealLocalSeries K p) = idealNormArithmetic K (p ^ k) := by
  simp [idealLocalSeries]

@[simp] theorem constantCoeff_idealLocalSeries (p : ℕ) :
    PowerSeries.constantCoeff (idealLocalSeries K p) = 1 := by
  simp [idealLocalSeries, PowerSeries.constantCoeff_mk]

/-- Every exponent in the local denominator is positive. -/
theorem primeIdealsOver_inertiaDeg_pos {p : ℕ} (P : PrimeIdealsOver K p) :
    0 < P.1.inertiaDeg ℤ := Ideal.inertiaDeg_pos P.1 ℤ

/-- The norm of a prime above `p` is `p` raised to its inertia degree. -/
theorem primeIdealsOver_absNorm {p : ℕ} (P : PrimeIdealsOver K p) :
    Ideal.absNorm P.1 = p ^ P.1.inertiaDeg ℤ :=
  (Ideal.pow_inertiaDeg p P.1).symm

private theorem primeIdealsOver_ne_bot {p : ℕ} (hp : p.Prime)
    (P : PrimeIdealsOver K p) : P.1 ≠ ⊥ :=
  Ideal.ne_bot_of_mem_primesOver (by simpa using hp.ne_zero) P.2

private theorem primeIdealsOver_prime {p : ℕ} (hp : p.Prime)
    (P : PrimeIdealsOver K p) : Prime P.1 :=
  Ideal.prime_of_isPrime (primeIdealsOver_ne_bot K hp P) P.2.1

private theorem primeIdealsOver_not_dvd {p : ℕ} (hp : p.Prime)
    {P Q : PrimeIdealsOver K p} (h : P ≠ Q) : ¬ P.1 ∣ Q.1 := by
  intro hd
  have hQ := Q.2.1.isMaximal (primeIdealsOver_ne_bot K hp Q)
  exact h (Subtype.ext ((hQ.eq_of_le P.2.1.ne_top (Ideal.dvd_iff_le.mp hd)).symm))

/- ## Deleting primes from a norm fibre -/

/-- Ideals of norm `p^k` not divisible by any of the primes in `S`. -/
private def localAvoidingFibre (p : ℕ) (S : Finset (PrimeIdealsOver K p)) (k : ℕ) :=
  {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k ∧ ∀ P ∈ S, ¬ P.1 ∣ I}

private instance localAvoidingFibre_finite (p : ℕ) (S : Finset (PrimeIdealsOver K p))
    (k : ℕ) : Finite (localAvoidingFibre K p S k) := by
  apply Set.Finite.to_subtype
  exact (Ideal.finite_setOfPred_absNorm_eq (p ^ k)).subset fun _ h ↦ h.1

private def localAvoidingSeries (p : ℕ) (S : Finset (PrimeIdealsOver K p)) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ (Nat.card (localAvoidingFibre K p S k) : ℝ)

private theorem localAvoidingFibre_mul {p : ℕ} (hp : p.Prime)
    {S : Finset (PrimeIdealsOver K p)} {P : PrimeIdealsOver K p} (hP : P ∉ S)
    {k : ℕ} (hk : P.1.inertiaDeg ℤ ≤ k) (J : localAvoidingFibre K p S (k - P.1.inertiaDeg ℤ)) :
    Ideal.absNorm (P.1 * J.1) = p ^ k ∧ ∀ Q ∈ S, ¬ Q.1 ∣ P.1 * J.1 := by
  constructor
  · rw [map_mul, primeIdealsOver_absNorm K P, J.2.1, ← pow_add, Nat.add_sub_of_le hk]
  · intro Q hQ hd
    rcases (primeIdealsOver_prime K hp Q).dvd_or_dvd hd with hQP | hQJ
    · exact primeIdealsOver_not_dvd K hp (P := Q) (Q := P)
        (by rintro rfl; exact hP hQ) hQP
    · exact J.2.2 Q hQ hQJ

private theorem localAvoidingFibre_div {p : ℕ} (hp : p.Prime)
    {S : Finset (PrimeIdealsOver K p)} {P : PrimeIdealsOver K p}
    {k : ℕ} (hk : P.1.inertiaDeg ℤ ≤ k) (I : localAvoidingFibre K p S k)
    {J : Ideal (𝓞 K)} (hJ : I.1 = P.1 * J) :
    Ideal.absNorm J = p ^ (k - P.1.inertiaDeg ℤ) ∧ ∀ Q ∈ S, ¬ Q.1 ∣ J := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _)
    calc
      p ^ P.1.inertiaDeg ℤ * Ideal.absNorm J = p ^ k := by
        rw [← primeIdealsOver_absNorm K P, ← map_mul, ← hJ, I.2.1]
      _ = p ^ P.1.inertiaDeg ℤ * p ^ (k - P.1.inertiaDeg ℤ) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
  · intro Q hQ hd
    exact I.2.2 Q hQ (hJ ▸ dvd_mul_of_dvd_right hd P.1)

private theorem localAvoidingFibre_not_dvd_of_lt {p : ℕ} (hp : p.Prime)
    {S : Finset (PrimeIdealsOver K p)} {P : PrimeIdealsOver K p}
    {k : ℕ} (hk : k < P.1.inertiaDeg ℤ) (I : localAvoidingFibre K p S k) :
    ¬ P.1 ∣ I.1 := by
  intro hd
  have hnorm := map_dvd Ideal.absNorm hd
  rw [primeIdealsOver_absNorm K P, I.2.1] at hnorm
  exact (not_le.mpr hk) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hnorm)


private def localAvoidingInsertEquiv (p : ℕ) (S : Finset (PrimeIdealsOver K p))
    (P : PrimeIdealsOver K p) (k : ℕ) :
    localAvoidingFibre K p (insert P S) k ≃
      {I : localAvoidingFibre K p S k // ¬ P.1 ∣ I.1} where
  toFun I := ⟨⟨I.1, I.2.1, fun Q hQ ↦ I.2.2 Q (Finset.mem_insert_of_mem hQ)⟩,
    I.2.2 P (Finset.mem_insert_self _ _)⟩
  invFun I := ⟨I.1.1, I.1.2.1, by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact I.2
    · exact I.1.2.2 Q hQ⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem localAvoidingFibre_card_divisible {p : ℕ} (hp : p.Prime)
    {S : Finset (PrimeIdealsOver K p)} {P : PrimeIdealsOver K p} (hP : P ∉ S)
    {k : ℕ} (hk : P.1.inertiaDeg ℤ ≤ k) :
    Nat.card {I : localAvoidingFibre K p S k // P.1 ∣ I.1} =
      Nat.card (localAvoidingFibre K p S (k - P.1.inertiaDeg ℤ)) := by
  let f : localAvoidingFibre K p S (k - P.1.inertiaDeg ℤ) →
      {I : localAvoidingFibre K p S k // P.1 ∣ I.1} := fun J ↦
    ⟨⟨P.1 * J.1, localAvoidingFibre_mul K hp hP hk J⟩, dvd_mul_right _ _⟩
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro J J' heq
    exact Subtype.ext (mul_left_cancel₀ (primeIdealsOver_ne_bot K hp P)
      (congrArg (fun I ↦ I.1.1) heq))
  · intro I
    obtain ⟨J, hJ⟩ := I.2
    exact ⟨⟨J, localAvoidingFibre_div K hp hk I.1 hJ⟩,
      Subtype.ext (Subtype.ext hJ.symm)⟩

private theorem localAvoidingFibre_card_insert {p : ℕ} (hp : p.Prime)
    {S : Finset (PrimeIdealsOver K p)} {P : PrimeIdealsOver K p} (hP : P ∉ S)
    {k : ℕ} (hk : P.1.inertiaDeg ℤ ≤ k) :
    Nat.card (localAvoidingFibre K p S k) =
      Nat.card (localAvoidingFibre K p (insert P S) k) +
        Nat.card (localAvoidingFibre K p S (k - P.1.inertiaDeg ℤ)) := by
  classical
  have h := Nat.card_congr
    (Equiv.sumCompl (fun I : localAvoidingFibre K p S k ↦ P.1 ∣ I.1))
  rw [Nat.card_sum, localAvoidingFibre_card_divisible K hp hP hk,
    ← Nat.card_congr (localAvoidingInsertEquiv K p S P k), add_comm] at h
  exact h.symm

private theorem localAvoidingFibre_card_insert_of_lt {p : ℕ} (hp : p.Prime)
    {S : Finset (PrimeIdealsOver K p)} {P : PrimeIdealsOver K p}
    {k : ℕ} (hk : k < P.1.inertiaDeg ℤ) :
    Nat.card (localAvoidingFibre K p (insert P S) k) =
      Nat.card (localAvoidingFibre K p S k) := by
  classical
  rw [Nat.card_congr (localAvoidingInsertEquiv K p S P k)]
  have h : (fun I : localAvoidingFibre K p S k ↦ ¬ P.1 ∣ I.1) = fun _ ↦ True :=
    funext fun I ↦ propext (iff_true_intro (localAvoidingFibre_not_dvd_of_lt K hp hk I))
  rw [h, Nat.card_subtype_true]

private theorem localAvoidingSeries_insert {p : ℕ} (hp : p.Prime)
    {S : Finset (PrimeIdealsOver K p)} {P : PrimeIdealsOver K p} (hP : P ∉ S) :
    localAvoidingSeries K p (insert P S) =
      localAvoidingSeries K p S * (1 - PowerSeries.X ^ P.1.inertiaDeg ℤ) := by
  classical
  ext k
  simp only [localAvoidingSeries, mul_sub, mul_one, map_sub,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  by_cases hk : P.1.inertiaDeg ℤ ≤ k
  · rw [if_pos hk]
    have h : (Nat.card (localAvoidingFibre K p S k) : ℝ) =
        (Nat.card (localAvoidingFibre K p (insert P S) k) : ℝ) +
          (Nat.card (localAvoidingFibre K p S (k - P.1.inertiaDeg ℤ)) : ℝ) := by
      exact_mod_cast localAvoidingFibre_card_insert K hp hP hk
    linarith
  · rw [if_neg hk, sub_zero, localAvoidingFibre_card_insert_of_lt K hp (not_le.mp hk)]

private theorem localAvoidingSeries_empty {p : ℕ} (hp : p.Prime) :
    localAvoidingSeries K p ∅ = idealLocalSeries K p := by
  ext k
  simp [localAvoidingSeries, localAvoidingFibre, idealLocalSeries,
    idealNormArithmetic_apply K (pow_pos hp.pos k)]

private theorem localAvoidingSeries_eq_mul_prod {p : ℕ} (hp : p.Prime)
    (S : Finset (PrimeIdealsOver K p)) :
    localAvoidingSeries K p S = idealLocalSeries K p *
      ∏ P ∈ S, (1 - PowerSeries.X ^ P.1.inertiaDeg ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using localAvoidingSeries_empty K hp
  | @insert P S hP ih =>
      rw [localAvoidingSeries_insert K hp hP, ih, Finset.prod_insert hP]
      ring

private theorem localAvoidingFibre_univ_eq_top {p : ℕ} (hp : p.Prime) {k : ℕ}
    (I : localAvoidingFibre K p Finset.univ k) : I.1 = ⊤ := by
  by_contra hI
  obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal I.1 hI
  have hpow : (p : 𝓞 K) ^ k ∈ Q :=
    hIQ (by simpa [I.2.1] using Ideal.absNorm_mem I.1)
  have hlies : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hQ.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
      (by simpa using hQ.isPrime.mem_of_pow_mem k hpow)
  exact I.2.2 ⟨Q, hQ.isPrime, hlies⟩ (Finset.mem_univ _) (Ideal.dvd_iff_le.mpr hIQ)

private theorem localAvoidingSeries_univ {p : ℕ} (hp : p.Prime) :
    localAvoidingSeries K p Finset.univ = 1 := by
  classical
  ext k
  simp only [localAvoidingSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hk : k = 0
  · subst k
    have htop (P : PrimeIdealsOver K p) : ¬ P.1 ∣ (⊤ : Ideal (𝓞 K)) := by
      simpa [Ideal.dvd_iff_le] using P.2.1.ne_top
    have hc : Nat.card (localAvoidingFibre K p Finset.univ 0) = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨⟨⊤, by simp, fun P _ ↦ htop P⟩, fun I ↦ ?_⟩
      exact Subtype.ext (localAvoidingFibre_univ_eq_top K hp I)
    simpa using congrArg (fun n : ℕ ↦ (n : ℝ)) hc
  · have : IsEmpty (localAvoidingFibre K p Finset.univ k) := ⟨fun I ↦ by
      have h := I.2.1
      rw [localAvoidingFibre_univ_eq_top K hp I, Ideal.absNorm_top] at h
      exact (ne_of_gt (Nat.one_lt_pow hk hp.one_lt)) h.symm⟩
    simp [hk]

/-- The polynomial-to-series map preserves the defining finite product. -/
theorem idealLocalPolynomial_toPowerSeries (p : ℕ) :
    (idealLocalPolynomial K p).toPowerSeries =
      ∏ P : PrimeIdealsOver K p, (1 - PowerSeries.X ^ P.1.inertiaDeg ℤ) := by
  classical
  change Polynomial.coeToPowerSeries.ringHom (∏ P : PrimeIdealsOver K p,
    (1 - Polynomial.X ^ P.1.inertiaDeg ℤ)) = _
  simp

/-- The finite local Euler identity, proved by counting ideal-norm fibres. -/
theorem idealLocalSeries_mul_idealLocalPolynomial {p : ℕ} (hp : p.Prime) :
    idealLocalSeries K p * (idealLocalPolynomial K p).toPowerSeries = 1 := by
  rw [idealLocalPolynomial_toPowerSeries,
    ← localAvoidingSeries_eq_mul_prod K hp, localAvoidingSeries_univ K hp]

/-- An unbundled version of the local Euler identity. -/
theorem idealNormArithmetic_local_euler {p : ℕ} (hp : p.Prime) :
    (PowerSeries.mk fun k ↦ idealNormArithmetic K (p ^ k)) *
      (idealLocalPolynomial K p).toPowerSeries = 1 :=
  idealLocalSeries_mul_idealLocalPolynomial K hp


/- ## Constant and linear terms, and degree bounds -/

@[simp] theorem coeff_zero_idealLocalPolynomial (p : ℕ) :
    (idealLocalPolynomial K p).coeff 0 = 1 := by
  classical
  rw [← Polynomial.constantCoeff_coe, idealLocalPolynomial_toPowerSeries]
  simp only [map_prod, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
  exact Finset.prod_eq_one fun P _ ↦ by
    rw [zero_pow (primeIdealsOver_inertiaDeg_pos K P).ne', sub_zero]

@[simp] theorem constantCoeff_idealLocalPolynomial (p : ℕ) :
    PowerSeries.constantCoeff (idealLocalPolynomial K p).toPowerSeries = 1 :=
  coeff_zero_idealLocalPolynomial K p

/-- The first-order term cancels the prime coefficient of ideal counting. -/
theorem coeff_one_idealLocalPolynomial {p : ℕ} (hp : p.Prime) :
    (idealLocalPolynomial K p).coeff 1 = -idealNormArithmetic K p := by
  have h := congrArg (PowerSeries.coeff 1) (idealLocalSeries_mul_idealLocalPolynomial K hp)
  rw [PowerSeries.coeff_one_mul] at h
  simp only [coeff_idealLocalSeries, pow_one, constantCoeff_idealLocalPolynomial,
    Polynomial.coeff_coe, constantCoeff_idealLocalSeries, mul_one,
    PowerSeries.coeff_one, if_neg (by decide : ¬ (1 : ℕ) = 0)] at h
  linarith

/-- The sum of the residue-field degrees is at most the field degree. -/
theorem sum_inertiaDeg_primeIdealsOver_le_finrank {p : ℕ} (hp : p.Prime) :
    ∑ P : PrimeIdealsOver K p, P.1.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← NumberField.RingOfIntegers.rank,
    ← Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)]
  exact Finset.sum_le_sum fun P _ ↦
    Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos P.1 ℤ)

/-- There are at most `[K : ℚ]` prime ideals above any rational prime. -/
theorem primeIdealsOver_card_le_finrank {p : ℕ} (hp : p.Prime) :
    Fintype.card (PrimeIdealsOver K p) ≤ Module.finrank ℚ K := by
  calc
    _ = ∑ _P : PrimeIdealsOver K p, 1 := by simp
    _ ≤ ∑ P : PrimeIdealsOver K p, P.1.inertiaDeg ℤ :=
      Finset.sum_le_sum fun P _ ↦ primeIdealsOver_inertiaDeg_pos K P
    _ ≤ _ := sum_inertiaDeg_primeIdealsOver_le_finrank K hp

/-- The local denominator has degree at most the degree of the number field. -/
theorem natDegree_idealLocalPolynomial_le {p : ℕ} (hp : p.Prime) :
    (idealLocalPolynomial K p).natDegree ≤ Module.finrank ℚ K := by
  classical
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun P _ ↦ ?_).trans
    (sum_inertiaDeg_primeIdealsOver_le_finrank K hp)
  exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

theorem degree_idealLocalPolynomial_le {p : ℕ} (hp : p.Prime) :
    (idealLocalPolynomial K p).degree ≤ (Module.finrank ℚ K : WithBot ℕ) :=
  Polynomial.degree_le_of_natDegree_le (natDegree_idealLocalPolynomial_le K hp)

/-- Coefficients above the field degree vanish. -/
theorem coeff_idealLocalPolynomial_eq_zero {p n : ℕ} (hp : p.Prime)
    (hn : Module.finrank ℚ K < n) : (idealLocalPolynomial K p).coeff n = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_idealLocalPolynomial_le K hp).trans_lt hn)

/- ## Absolute coefficient sums -/

/-- A finite product of binomials `1-X^f` has coefficient ℓ¹ norm at most `2^#S`.
The conclusion is stated for an arbitrary finite set of indices, not just its support. -/
theorem sum_abs_coeff_prod_one_sub_X_pow_le {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (t : Finset ℕ) :
    ∑ n ∈ t, |(∏ i ∈ S, (1 - Polynomial.X ^ f i) : Polynomial ℝ).coeff n| ≤
      (2 : ℝ) ^ S.card := by
  classical
  have hexp : (∏ i ∈ S, (1 - Polynomial.X ^ f i) : Polynomial ℝ) =
      ∑ u ∈ S.powerset, Polynomial.monomial (∑ i ∈ u, f i) ((-1 : ℝ) ^ u.card) := by
    rw [Finset.prod_sub]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
    have hneg : (-1 : Polynomial ℝ) = Polynomial.C (-1 : ℝ) := by simp
    rw [hneg, ← map_pow, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hexp]
  simp only [Polynomial.finsetSum_coeff]
  calc
    _ ≤ ∑ n ∈ t, ∑ u ∈ S.powerset,
        |(Polynomial.monomial (∑ i ∈ u, f i) ((-1 : ℝ) ^ u.card)).coeff n| :=
      Finset.sum_le_sum fun n _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u ∈ S.powerset, ∑ n ∈ t,
        |(Polynomial.monomial (∑ i ∈ u, f i) ((-1 : ℝ) ^ u.card)).coeff n| :=
      Finset.sum_comm
    _ ≤ ∑ _u ∈ S.powerset, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      simp only [Polynomial.coeff_monomial, apply_ite abs, abs_pow, abs_neg,
        abs_one, one_pow, abs_zero, Finset.sum_ite_eq]
      split_ifs <;> norm_num
    _ = (2 : ℝ) ^ S.card := by simp

/-- The stronger bound in terms of the actual number of primes above `p`. -/
theorem sum_abs_coeff_idealLocalPolynomial_le_card (p : ℕ) (t : Finset ℕ) :
    ∑ n ∈ t, |(idealLocalPolynomial K p).coeff n| ≤
      (2 : ℝ) ^ Fintype.card (PrimeIdealsOver K p) := by
  simpa [idealLocalPolynomial] using sum_abs_coeff_prod_one_sub_X_pow_le
    (Finset.univ : Finset (PrimeIdealsOver K p)) (fun P ↦ P.1.inertiaDeg ℤ) t

/-- Uniform absolute coefficient-sum bound, valid on every finite set of indices. -/
theorem sum_abs_coeff_idealLocalPolynomial_le {p : ℕ} (hp : p.Prime) (t : Finset ℕ) :
    ∑ n ∈ t, |(idealLocalPolynomial K p).coeff n| ≤ (2 : ℝ) ^ Module.finrank ℚ K :=
  (sum_abs_coeff_idealLocalPolynomial_le_card K p t).trans
    (pow_le_pow_right₀ (by norm_num) (primeIdealsOver_card_le_finrank K hp))

/-- In particular, the full coefficient ℓ¹ norm is bounded by `2^[K:ℚ]`. -/
theorem idealLocalPolynomial_l1_le {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ (idealLocalPolynomial K p).support, |(idealLocalPolynomial K p).coeff n| ≤
      (2 : ℝ) ^ Module.finrank ℚ K :=
  sum_abs_coeff_idealLocalPolynomial_le K hp _

/-- Every coefficient of every local denominator obeys the same bound. -/
theorem abs_coeff_idealLocalPolynomial_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    |(idealLocalPolynomial K p).coeff n| ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
  simpa using sum_abs_coeff_idealLocalPolynomial_le K hp {n}


/- ## Interfaces for a local correction series -/

/-- Multiplication by the local denominator does not change the constant term. -/
@[simp] theorem constantCoeff_mul_idealLocalPolynomial (p : ℕ) (F : PowerSeries ℝ) :
    PowerSeries.constantCoeff (F * (idealLocalPolynomial K p).toPowerSeries) =
      PowerSeries.constantCoeff F := by
  simp

/-- The exact linear term of a correction `F * P_p`. -/
theorem coeff_one_mul_idealLocalPolynomial {p : ℕ} (hp : p.Prime) (F : PowerSeries ℝ) :
    PowerSeries.coeff 1 (F * (idealLocalPolynomial K p).toPowerSeries) =
      PowerSeries.coeff 1 F - idealNormArithmetic K p * PowerSeries.constantCoeff F := by
  rw [PowerSeries.coeff_one_mul]
  simp only [constantCoeff_idealLocalPolynomial, Polynomial.coeff_coe,
    coeff_one_idealLocalPolynomial K hp, mul_one, neg_mul, sub_eq_add_neg]

/-- At a good prime, equality of root and ideal coefficients kills the linear term.
This applies to any normalized root-counting series, without importing its construction. -/
theorem coeff_one_mul_idealLocalPolynomial_eq_zero {p : ℕ} (hp : p.Prime)
    {F : PowerSeries ℝ} (hF0 : PowerSeries.constantCoeff F = 1)
    (hF1 : PowerSeries.coeff 1 F = idealNormArithmetic K p) :
    PowerSeries.coeff 1 (F * (idealLocalPolynomial K p).toPowerSeries) = 0 := by
  rw [coeff_one_mul_idealLocalPolynomial K hp, hF0, hF1, mul_one, sub_self]

/-- A bound for the coefficients of `F` gives a uniform bound for the correction.
Only coefficients of `F` up to the index under consideration need to be bounded. -/
theorem abs_coeff_mul_idealLocalPolynomial_le {p : ℕ} (hp : p.Prime)
    (F : PowerSeries ℝ) {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hF : ∀ k ≤ n, |PowerSeries.coeff k F| ≤ C) :
    |PowerSeries.coeff n (F * (idealLocalPolynomial K p).toPowerSeries)| ≤
      C * (2 : ℝ) ^ Module.finrank ℚ K := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        |(idealLocalPolynomial K p).coeff i * PowerSeries.coeff (n - i) F| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (n + 1),
        |(idealLocalPolynomial K p).coeff i| * |PowerSeries.coeff (n - i) F| := by
      simp only [abs_mul]
    _ ≤ ∑ i ∈ Finset.range (n + 1), |(idealLocalPolynomial K p).coeff i| * C :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hF (n - i) (Nat.sub_le _ _))
        (abs_nonneg _)
    _ = C * ∑ i ∈ Finset.range (n + 1), |(idealLocalPolynomial K p).coeff i| := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_coeff_idealLocalPolynomial_le K hp _) hC

/-- The corrected series reconstructs `F` when multiplied by the ideal series. -/
theorem idealLocalSeries_mul_correction {p : ℕ} (hp : p.Prime) (F : PowerSeries ℝ) :
    idealLocalSeries K p * (F * (idealLocalPolynomial K p).toPowerSeries) = F := by
  rw [mul_left_comm, idealLocalSeries_mul_idealLocalPolynomial K hp, mul_one]

/-- The denominator is positive inside the real interval `[0,1)`. In particular
it is positive at `1/p`, as needed when evaluating local correction factors. -/
theorem eval_idealLocalPolynomial_pos (p : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    0 < (idealLocalPolynomial K p).eval x := by
  classical
  rw [idealLocalPolynomial, Polynomial.eval_prod]
  apply Finset.prod_pos
  intro P _
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  exact sub_pos.mpr (pow_lt_one₀ hx hx1 (primeIdealsOver_inertiaDeg_pos K P).ne')

end

end Erdos975
