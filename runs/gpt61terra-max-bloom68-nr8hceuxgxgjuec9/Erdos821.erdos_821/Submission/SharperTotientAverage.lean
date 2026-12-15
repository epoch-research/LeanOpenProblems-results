import Mathlib

/-!
# A sharper reciprocal-totient average

This file is independent of the Erdős 821 specification.  It proves a purely
arithmetic estimate, without any prime-pair sieve hypothesis.
-/

namespace Erdos821.SharperTotientAverage

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

set_option maxHeartbeats 1000000

/-- Euler's totient, regarded as a real-valued arithmetic function. -/
noncomputable def phiAF : ArithmeticFunction ℝ :=
  ⟨fun n => (n.totient : ℝ), by simp⟩

@[simp] theorem phiAF_apply (n : ℕ) : phiAF n = (n.totient : ℝ) := rfl

theorem phiAF_multiplicative : phiAF.IsMultiplicative := by
  constructor
  · simp [phiAF]
  · intro m n hmn
    simp [phiAF, Nat.totient_mul hmn]

/-- The exact divisor coefficient `μ(d)^2/φ(d)`. -/
noncomputable def squarefreeReciprocalPhi : ArithmeticFunction ℝ :=
  (((ArithmeticFunction.moebius : ArithmeticFunction ℝ).ppow 2).pdiv phiAF)

@[simp] theorem squarefreeReciprocalPhi_apply (n : ℕ) :
    squarefreeReciprocalPhi n = (ArithmeticFunction.moebius n : ℝ) ^ 2 / (n.totient : ℝ) := by
  simp [squarefreeReciprocalPhi]

theorem squarefreeReciprocalPhi_multiplicative : squarefreeReciprocalPhi.IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_moebius.intCast.ppow).pdiv phiAF_multiplicative

/-- `n/φ(n)` as a multiplicative arithmetic function. -/
noncomputable def totientRatio : ArithmeticFunction ℝ :=
  (ArithmeticFunction.id : ArithmeticFunction ℝ).pdiv phiAF

@[simp] theorem totientRatio_apply (n : ℕ) :
    totientRatio n = (n : ℝ) / (n.totient : ℝ) := by
  simp [totientRatio]

theorem totientRatio_multiplicative : totientRatio.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_id.natCast.pdiv phiAF_multiplicative

/-- For positive exponents, the squarefree divisor sum has just two terms. -/
lemma squarefreeReciprocalPhi_sum_prime_pow (p k : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p ^ (k + 1)).divisors, squarefreeReciprocalPhi d) =
      1 + 1 / ((p : ℝ) - 1) := by
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
  have hsum : (∑ j ∈ Finset.range (k + 1), squarefreeReciprocalPhi (p ^ (j + 1))) =
      1 / ((p : ℝ) - 1) := by
    calc
      _ = squarefreeReciprocalPhi p := by
        have hs : (∑ j ∈ Finset.range (k + 1), squarefreeReciprocalPhi (p ^ (j + 1))) =
            squarefreeReciprocalPhi (p ^ (0 + 1)) := by
          apply Finset.sum_eq_single 0
          · intro j hj hj0
            simp [squarefreeReciprocalPhi_apply,
              ArithmeticFunction.moebius_apply_prime_pow hp (by omega : j + 1 ≠ 0), hj0]
          · intro h
            exact (h (Finset.mem_range.mpr (by omega))).elim
        simpa only [zero_add, pow_one] using hs
      _ = 1 / ((p : ℝ) - 1) := by
        simp [squarefreeReciprocalPhi_apply, ArithmeticFunction.moebius_apply_prime hp,
          Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  rw [hsum]
  simp [squarefreeReciprocalPhi_apply]
  ring

/-- Exact divisor identity: `n/φ(n) = ∑_{d∣n} μ(d)^2/φ(d)`. -/
theorem totientRatio_eq_squarefree_divisor_sum (n : ℕ) :
    (n : ℝ) / n.totient = ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ) := by
  have hfun : totientRatio = (ζ : ArithmeticFunction ℝ) * squarefreeReciprocalPhi := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      totientRatio_multiplicative _
      (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
        squarefreeReciprocalPhi_multiplicative)).2
    intro p k hp
    cases k with
    | zero => simp [totientRatio_apply]
    | succ k =>
      rw [totientRatio_apply, ArithmeticFunction.coe_zeta_mul_apply,
        squarefreeReciprocalPhi_sum_prime_pow p k hp]
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hk0 : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ hp0
      rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_pow, pow_succ]
      field_simp [ne_of_gt (sub_pos.mpr hp1)]
      ring
  have h := DFunLike.congr_fun hfun n
  rw [totientRatio_apply, ArithmeticFunction.coe_zeta_mul_apply] at h
  simpa only [squarefreeReciprocalPhi_apply] using h

/-- The nonnegative coefficient `μ(d)^2/(d φ(d))`. -/
noncomputable def squarefreeCoefficient : ArithmeticFunction ℝ :=
  squarefreeReciprocalPhi.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

@[simp] theorem squarefreeCoefficient_apply (n : ℕ) :
    squarefreeCoefficient n =
      ((ArithmeticFunction.moebius n : ℝ) ^ 2 / (n.totient : ℝ)) / (n : ℝ) := by
  simp [squarefreeCoefficient]

/-- The same coefficient with the denominator written as a single product. -/
theorem squarefreeCoefficient_eq (n : ℕ) :
    squarefreeCoefficient n =
      (ArithmeticFunction.moebius n : ℝ) ^ 2 / ((n : ℝ) * (n.totient : ℝ)) := by
  rw [squarefreeCoefficient_apply, div_div, mul_comm]

theorem squarefreeCoefficient_multiplicative : squarefreeCoefficient.IsMultiplicative :=
  squarefreeReciprocalPhi_multiplicative.pdiv ArithmeticFunction.isMultiplicative_id.natCast

theorem squarefreeCoefficient_nonneg (n : ℕ) : 0 ≤ squarefreeCoefficient n := by
  rw [squarefreeCoefficient_apply]
  positivity

theorem squarefreeCoefficient_eq_zero_of_not_squarefree {n : ℕ} (hn : ¬Squarefree n) :
    squarefreeCoefficient n = 0 := by
  simp [squarefreeCoefficient_apply, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]

theorem squarefreeCoefficient_prime {p : ℕ} (hp : p.Prime) :
    squarefreeCoefficient p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  rw [squarefreeCoefficient_apply, ArithmeticFunction.moebius_apply_prime hp,
    Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  norm_num [div_eq_mul_inv, mul_comm]

/-- A finite Euler-product bound for the truncated squarefree coefficients. -/
theorem coefficient_sum_le_prime_product (M : ℕ) :
    ∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d ≤
      ∏ p ∈ M.primesLE, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  classical
  have hfilter : (∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d) =
      ∑ d ∈ (Finset.Ioc 0 M).filter Squarefree, squarefreeCoefficient d := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : Squarefree d
    · simp [h]
    · simp [h, squarefreeCoefficient_eq_zero_of_not_squarefree h]
  have hsubset : (Finset.Ioc 0 M).filter Squarefree ⊆ (primorial M).divisors := by
    intro d hd
    obtain ⟨hd, hsq⟩ := Finset.mem_filter.mp hd
    have hdM : d ≤ M := (Finset.mem_Ioc.mp hd).2
    have hdiv : d ∣ primorial M :=
      dvd_trans hsq.dvd_primorial (primorial_dvd_primorial hdM)
    exact Nat.mem_divisors.mpr ⟨hdiv, primorial_ne_zero M⟩
  rw [hfilter]
  calc
    (∑ d ∈ (Finset.Ioc 0 M).filter Squarefree, squarefreeCoefficient d) ≤
        ∑ d ∈ (primorial M).divisors, squarefreeCoefficient d := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun d _ _ => squarefreeCoefficient_nonneg d)
    _ = ∏ p ∈ (primorial M).primeFactors, (1 + squarefreeCoefficient p) := by
      symm
      exact squarefreeCoefficient_multiplicative.prodPrimeFactors_one_add_of_squarefree
        (squarefree_primorial M)
    _ = ∏ p ∈ M.primesLE, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [primeFactors_primorial]
      apply Finset.prod_congr rfl
      intro p hp
      rw [squarefreeCoefficient_prime (Nat.prime_of_mem_primesLE hp)]

/-- The local Euler factor is `1 + primeWeight p`. -/
noncomputable def primeWeight (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * ((n : ℝ) - 1))

theorem primeWeight_nonneg (n : ℕ) : 0 ≤ primeWeight n := by
  by_cases hn : n = 0
  · simp [primeWeight, hn]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.mpr hn1))

lemma primeWeight_eq_sub (n : ℕ) (hn : 2 ≤ n) :
    primeWeight n = 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hnsub : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold primeWeight
  field_simp
  ring

/-- The full integer tail dominates any prime tail, and telescopes. -/
lemma primeWeight_sum_Ico_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ico a b, primeWeight n) ≤ 1 / ((a : ℝ) - 1) := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) - 1)
  have heq : (∑ n ∈ Finset.Ico a b, primeWeight n) = f a - f b := by
    calc
      _ = ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn2 : 2 ≤ n := le_trans ha (Finset.mem_Ico.mp hn).1
        rw [primeWeight_eq_sub n hn2]
        simp [f]
      _ = -(∑ n ∈ Finset.Ico a b, (f (n + 1) - f n)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro n hn
        ring
      _ = f a - f b := by rw [Finset.sum_Ico_sub f hab]; ring
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hnonneg : 0 ≤ f b := by
    dsimp [f]
    exact div_nonneg (by norm_num) (sub_nonneg.mpr hb1)
  rw [heq]
  dsimp [f] at *
  linarith

/-- Above 23, the next possible prime is at least 29. -/
lemma prime_ge_twenty_nine {p : ℕ} (hp : p.Prime) (hp23 : 23 < p) : 29 ≤ p := by
  by_contra h
  have hlt : p < 29 := by omega
  interval_cases p <;> norm_num at hp

/-- The exact product over the primes through 23. -/
lemma small_prime_product :
    (∏ p ∈ (23 : ℕ).primesLE, (1 + primeWeight p)) =
      (709490748421 / 368193126400 : ℝ) := by
  have hp : (23 : ℕ).primesLE = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by decide
  rw [hp]
  norm_num [primeWeight, Finset.prod_insert, Finset.prod_singleton]

/-- The Euler product is strictly below `1.9971`.  The first nine prime
factors are explicit; the remaining prime sum is bounded by the telescoping
sum over all integers from 29 onward. -/
theorem prime_product_le_19971_div_10000 (M : ℕ) :
    (∏ p ∈ M.primesLE, (1 + primeWeight p)) ≤ (19971 / 10000 : ℝ) := by
  classical
  let small : Finset ℕ := (23 : ℕ).primesLE
  let large : Finset ℕ := M.primesLE \ small
  have hsubset : M.primesLE ⊆ small ∪ large := by
    intro p hp
    by_cases h : p ∈ small
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
  have hdisjoint : Disjoint small large := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (Finset.mem_sdiff.mp hp').2 hp
  have hlarge_subset : large ⊆ Finset.Ico 29 (M + 29) := by
    intro p hp
    obtain ⟨hpM, hpnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpMle, hpprime⟩ := Nat.mem_primesLE.mp hpM
    have hp23 : 23 < p := by
      by_contra h
      have hle : p ≤ 23 := by omega
      exact hpnot (Nat.mem_primesLE.mpr ⟨hle, hpprime⟩)
    exact Finset.mem_Ico.mpr ⟨prime_ge_twenty_nine hpprime hp23, by omega⟩
  have hsum : (∑ p ∈ large, primeWeight p) ≤ (1 / 28 : ℝ) := by
    calc
      _ ≤ ∑ n ∈ Finset.Ico 29 (M + 29), primeWeight n :=
        Finset.sum_le_sum_of_subset_of_nonneg hlarge_subset (fun n _ _ => primeWeight_nonneg n)
      _ ≤ 1 / ((29 : ℝ) - 1) := primeWeight_sum_Ico_le 29 (M + 29) (by norm_num) (by omega)
      _ = 1 / 28 := by norm_num
  have hlarge : (∏ p ∈ large, (1 + primeWeight p)) ≤ (57 / 55 : ℝ) := by
    calc
      _ ≤ Real.exp (∑ p ∈ large, primeWeight p) :=
        Real.prod_one_add_le_exp_sum large primeWeight_nonneg
      _ ≤ Real.exp (1 / 28) := Real.exp_le_exp.mpr hsum
      _ ≤ (2 + (1 / 28 : ℝ)) / (2 - 1 / 28) :=
        Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)
      _ = 57 / 55 := by norm_num
  have hprod : (∏ p ∈ M.primesLE, (1 + primeWeight p)) ≤
      (∏ p ∈ small, (1 + primeWeight p)) * (∏ p ∈ large, (1 + primeWeight p)) := by
    calc
      _ ≤ ∏ p ∈ small ∪ large, (1 + primeWeight p) := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsubset
        · intro p hp
          linarith [primeWeight_nonneg p]
        · intro p hp hp'
          linarith [primeWeight_nonneg p]
      _ = _ := Finset.prod_union hdisjoint
  calc
    _ ≤ (∏ p ∈ small, (1 + primeWeight p)) *
        (∏ p ∈ large, (1 + primeWeight p)) := hprod
    _ = (709490748421 / 368193126400 : ℝ) *
        (∏ p ∈ large, (1 + primeWeight p)) := by rw [small_prime_product]
    _ ≤ (709490748421 / 368193126400 : ℝ) * (57 / 55) :=
      mul_le_mul_of_nonneg_left hlarge (by norm_num)
    _ ≤ (19971 / 10000 : ℝ) := by norm_num

/-- The truncated exact coefficient sum is bounded by an explicit constant
strictly less than two. -/
theorem coefficient_sum_le_19971_div_10000 (M : ℕ) :
    (∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d) ≤ (19971 / 10000 : ℝ) := by
  calc
    _ ≤ ∏ p ∈ M.primesLE, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
      coefficient_sum_le_prime_product M
    _ = ∏ p ∈ M.primesLE, (1 + primeWeight p) := rfl
    _ ≤ (19971 / 10000 : ℝ) := prime_product_le_19971_div_10000 M

/-- The same coefficient sum also controls the unweighted average of `n/φ(n)`. -/
theorem sum_totient_ratio_le_coefficient_sum (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, (k : ℝ) / (k.totient : ℝ)) ≤
      (∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d) * (M : ℝ) := by
  have hratio (n : ℕ) :
      (n : ℝ) / n.totient = (squarefreeReciprocalPhi * (ζ : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    simpa only [squarefreeReciprocalPhi_apply] using totientRatio_eq_squarefree_divisor_sum n
  calc
    (∑ k ∈ Finset.Ioc 0 M, (k : ℝ) / (k.totient : ℝ)) =
        ∑ k ∈ Finset.Ioc 0 M, (squarefreeReciprocalPhi * (ζ : ArithmeticFunction ℝ)) k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hratio k
    _ = ∑ d ∈ Finset.Ioc 0 M, squarefreeReciprocalPhi d * ((M / d : ℕ) : ℝ) :=
      ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum squarefreeReciprocalPhi M
    _ ≤ ∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d * (M : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd0 : (d : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Finset.mem_Ioc.mp hd).1)
      have hcoeff : squarefreeReciprocalPhi d = squarefreeCoefficient d * (d : ℝ) := by
        simp only [squarefreeCoefficient, ArithmeticFunction.pdiv_apply,
          ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply]
        exact (div_mul_cancel₀ _ hd0).symm
      have hfloor : (d : ℝ) * ((M / d : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.mul_div_le M d
      calc
        _ = squarefreeCoefficient d * ((d : ℝ) * ((M / d : ℕ) : ℝ)) := by rw [hcoeff]; ring
        _ ≤ squarefreeCoefficient d * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hfloor (squarefreeCoefficient_nonneg d)
    _ = (∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d) * (M : ℝ) :=
      (Finset.sum_mul ..).symm

/-- Companion estimate for `∑_{k≤M} k/φ(k)`, with the same constant. -/
theorem sum_totient_ratio_le_19971_div_10000 (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, (k : ℝ) / (k.totient : ℝ)) ≤
      (19971 / 10000 : ℝ) * (M : ℝ) := by
  exact (sum_totient_ratio_le_coefficient_sum M).trans
    (mul_le_mul_of_nonneg_right (coefficient_sum_le_19971_div_10000 M) (by positivity))

/-- The arithmetic function `n ↦ 1/n`, with the usual zero value at zero. -/
noncomputable def reciprocalNat : ArithmeticFunction ℝ :=
  (ζ : ArithmeticFunction ℝ).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

@[simp] theorem reciprocalNat_apply (n : ℕ) : reciprocalNat n = 1 / (n : ℝ) := by
  by_cases hn : n = 0
  · simp [reciprocalNat, hn]
  · simp [reciprocalNat, hn, ArithmeticFunction.zeta_apply]

/-- The divisor identity after distributing the factor `1/n`. -/
theorem weighted_divisor_identity (n : ℕ) :
    (squarefreeCoefficient * reciprocalNat) n =
      (∑ d ∈ n.divisors, squarefreeReciprocalPhi d) / (n : ℝ) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => squarefreeCoefficient a * reciprocalNat b),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv : d ∣ n := Nat.dvd_of_mem_divisors hd
  have heq : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [reciprocalNat_apply, ← heq]
  simp only [squarefreeCoefficient, ArithmeticFunction.pdiv_apply,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The reciprocal-totient function is exactly the Dirichlet convolution of
`μ²/(nφ(n))` with `1/n`. -/
theorem reciprocal_totient_eq_convolution (n : ℕ) :
    1 / (n.totient : ℝ) = (squarefreeCoefficient * reciprocalNat) n := by
  rw [weighted_divisor_identity]
  have h : (∑ d ∈ n.divisors, squarefreeReciprocalPhi d) = (n : ℝ) / n.totient := by
    simpa only [squarefreeReciprocalPhi_apply] using
      (totientRatio_eq_squarefree_divisor_sum n).symm
  rw [h]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

lemma harmonic_eq_reciprocal_sum (M : ℕ) :
    (harmonic M : ℝ) = ∑ m ∈ Finset.Ioc 0 M, 1 / (m : ℝ) := by
  have hI : Finset.Ioc 0 M = Finset.Icc 1 M := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hI, harmonic_eq_sum_Icc]
  push_cast
  simp only [one_div]

lemma harmonic_nonneg_real (M : ℕ) : 0 ≤ (harmonic M : ℝ) := by
  rw [harmonic_eq_reciprocal_sum]
  exact Finset.sum_nonneg (fun i _ => by positivity)

/-- The harmonic-number bound with the exact, truncated squarefree coefficient
sum, before making any numerical estimate on that sum. -/
theorem sum_reciprocal_totient_le_coefficient_sum (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) ≤
      (∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d) * (harmonic M : ℝ) := by
  let H : ℝ := ∑ m ∈ Finset.Ioc 0 M, 1 / (m : ℝ)
  have hH : H = (harmonic M : ℝ) := (harmonic_eq_reciprocal_sum M).symm
  calc
    (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) =
        ∑ k ∈ Finset.Ioc 0 M, (squarefreeCoefficient * reciprocalNat) k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact reciprocal_totient_eq_convolution k
    _ = ∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d *
        (∑ m ∈ Finset.Ioc 0 (M / d), 1 / (m : ℝ)) := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      simp only [reciprocalNat_apply]
    _ ≤ ∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d * H := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (squarefreeCoefficient_nonneg d)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Ioc_subset_Ioc_right (Nat.div_le_self M d)
      · intro i _ _; positivity
    _ = (∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d) * H :=
      (Finset.sum_mul ..).symm
    _ = (∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d) *
        (harmonic M : ℝ) := by rw [hH]

/-- The preceding estimate in the explicit classical form
`∑_{k≤M} 1/φ(k) ≤ H_M ∑_{d≤M} μ(d)^2/(dφ(d))`. -/
theorem sum_reciprocal_totient_le_harmonic_mul_moebius_square_sum (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) ≤
      (harmonic M : ℝ) * ∑ d ∈ Finset.Ioc 0 M,
        (ArithmeticFunction.moebius d : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ)) := by
  calc
    _ ≤ (∑ d ∈ Finset.Ioc 0 M, squarefreeCoefficient d) * (harmonic M : ℝ) :=
      sum_reciprocal_totient_le_coefficient_sum M
    _ = (harmonic M : ℝ) * ∑ d ∈ Finset.Ioc 0 M,
        (ArithmeticFunction.moebius d : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ)) := by
      rw [mul_comm]
      congr 1
      exact Finset.sum_congr rfl (fun d _ => squarefreeCoefficient_eq d)

/-- Uniform bound in terms of the actual harmonic number, including `M = 0`.
The constant is exactly `19971/10000 = 1.9971`. -/
theorem sum_reciprocal_totient_le_19971_div_10000_harmonic (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) ≤
      (19971 / 10000 : ℝ) * (harmonic M : ℝ) := by
  exact (sum_reciprocal_totient_le_coefficient_sum M).trans
    (mul_le_mul_of_nonneg_right (coefficient_sum_le_19971_div_10000 M)
      (harmonic_nonneg_real M))

/-- A particularly simple corollary: `∑_{k≤M} 1/φ(k) ≤ 2 H_M`. -/
theorem sum_reciprocal_totient_le_two_harmonic (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) ≤
      2 * (harmonic M : ℝ) := by
  exact (sum_reciprocal_totient_le_19971_div_10000_harmonic M).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (harmonic_nonneg_real M))

/-- This matches the shape of the earlier `six` bound, with constant 1.9971. -/
theorem sum_reciprocal_totient_le_19971_div_10000 (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) ≤
      (19971 / 10000 : ℝ) * (1 + Real.log M) := by
  exact (sum_reciprocal_totient_le_19971_div_10000_harmonic M).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by norm_num))

end Erdos821.SharperTotientAverage

namespace Erdos821.TotientAverage

/-- A drop-in strengthening of `sum_reciprocal_totient_le_six`; this file does
not import or depend on the old result. -/
theorem sum_reciprocal_totient_le_19971_div_10000 (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) ≤
      (19971 / 10000 : ℝ) * (1 + Real.log M) :=
  Erdos821.SharperTotientAverage.sum_reciprocal_totient_le_19971_div_10000 M

/-- The same drop-in estimate with the simple constant two. -/
theorem sum_reciprocal_totient_le_two (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) ≤ 2 * (1 + Real.log M) := by
  exact (Erdos821.SharperTotientAverage.sum_reciprocal_totient_le_two_harmonic M).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by norm_num))

/-- The corresponding improvement of the unweighted ratio average. -/
theorem sum_ratio_le_19971_div_10000 (M : ℕ) :
    (∑ k ∈ Finset.Ioc 0 M, (k : ℝ) / (k.totient : ℝ)) ≤
      (19971 / 10000 : ℝ) * (M : ℝ) :=
  Erdos821.SharperTotientAverage.sum_totient_ratio_le_19971_div_10000 M

end Erdos821.TotientAverage
