/-
Copyright (c) 2026 LeanPool authors. All rights reserved.
Released under Apache 2.0 license as described in the LeanPool LICENSE.
The proof of `totient_sq_lower_bound` and its local arithmetic helpers are
adapted from LeanPool/LatticeTriangle/Solution.lean, lines 6891--6991.
-/
import Mathlib

/-!
# Elementary mean bounds for the totient singular factor

We prove elementary estimates for the factor `k / φ(k)` that occurs in an
upper sieve for prime pairs.  The results here are unconditional; they do not
include or assume a prime-pair sieve estimate.
-/

namespace Erdos821.TotientAverage

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

lemma pred_sq_ge (p : ℕ) (hp : 3 ≤ p) : p ≤ (p - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 from by omega]
  ring_nf
  nlinarith

lemma odd_prime_pow_le_totient_sq (p k : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) (hk : 1 ≤ k) :
    p ^ k ≤ (p ^ k).totient ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [Nat.totient_prime_pow_succ hp, mul_pow]
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  calc p ^ (m + 1)
      = p ^ m * p := pow_succ p m
    _ ≤ p ^ m * (p - 1) ^ 2 := Nat.mul_le_mul_left _ (pred_sq_ge p hp3)
    _ ≤ (p ^ m) ^ 2 * (p - 1) ^ 2 := by
        apply Nat.mul_le_mul_right
        exact Nat.le_self_pow (by omega) _

lemma ordCompl_lt_of_dvd (n p : ℕ) (hn : 0 < n) (hp : Nat.Prime p) (hdvd : p ∣ n) :
    n / p ^ n.factorization p < n := by
  apply Nat.div_lt_self hn
  have hpos : 0 < n.factorization p := hp.factorization_pos_of_dvd (by omega) hdvd
  exact one_lt_pow' hp.one_lt (by omega)

lemma not_two_dvd_of_dvd_odd (n d : ℕ) (hodd : ¬ 2 ∣ n) (hdvd : d ∣ n) : ¬ 2 ∣ d := by
  intro h
  exact hodd (dvd_trans h hdvd)

lemma totient_sq_mul_of_coprime (a b : ℕ) (hcop : a.Coprime b)
    (ha : a ≤ a.totient ^ 2) (hb : b ≤ b.totient ^ 2) :
    a * b ≤ (a * b).totient ^ 2 := by
  have h₁ : (a * b).totient = a.totient * b.totient := Nat.totient_mul hcop
  rw [h₁, mul_pow]
  exact Nat.mul_le_mul ha hb

lemma odd_le_totient_sq (n : ℕ) (hn : 1 ≤ n) (hodd : ¬ 2 ∣ n) : n ≤ n.totient ^ 2 := by
  induction n using Nat.strongRec with
  | _ n ih =>
  obtain rfl | hn2 := eq_or_lt_of_le hn
  · simp [Nat.totient_one]
  · set p := n.minFac with hp_def
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    have hpodd : p ≠ 2 := fun heq => hodd (heq ▸ hpdvd)
    set v := n.factorization p
    set m := n / p ^ v
    have hm_lt : m < n := ordCompl_lt_of_dvd n p (by omega) hp hpdvd
    have hm_pos : 0 < m := Nat.ordCompl_pos p (by omega)
    have hm_odd : ¬ 2 ∣ m := not_two_dvd_of_dvd_odd n m hodd (Nat.ordCompl_dvd n p)
    have hn_eq : p ^ v * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hv_pos : 1 ≤ v := hp.factorization_pos_of_dvd (by omega) hpdvd
    have hcop : (p ^ v).Coprime m :=
      (Nat.coprime_pow_left_iff hv_pos p m).mpr (Nat.coprime_ordCompl hp (by omega))
    have hpv : p ^ v ≤ (p ^ v).totient ^ 2 :=
      odd_prime_pow_le_totient_sq p v hp hpodd hv_pos
    have hm_ih : m ≤ m.totient ^ 2 := ih m hm_lt hm_pos hm_odd
    calc n = p ^ v * m := hn_eq.symm
      _ ≤ (p ^ v * m).totient ^ 2 := totient_sq_mul_of_coprime _ _ hcop hpv hm_ih
      _ = n.totient ^ 2 := by rw [hn_eq]

lemma pow_two_le_two_mul_totient_sq (k : ℕ) (hk : 1 ≤ k) :
    2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
  have h₁ : (2 ^ k).totient = 2 ^ (k - 1) := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 2)] <;> cases k with
    | zero => contradiction
    | succ k => simp [mul_comm]
  rw [h₁]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  nlinarith [pow_pos (by norm_num : (0 : ℕ) < 2) m]

lemma totient_sq_lower_bound (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * n.totient ^ 2 := by
  set v := n.factorization 2 with hv_def
  set m := n / 2 ^ v with hm_def
  have hn_eq : 2 ^ v * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hn0 : n ≠ 0 := by omega
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hm_pos : 1 ≤ m := by
    by_contra h
    push Not at h
    interval_cases m
    simp at hn_eq; omega
  rcases v.eq_zero_or_pos with hv0 | hv_pos
  · rw [hv0] at hn_eq
    simp only [pow_zero, one_mul] at hn_eq
    rw [← hn_eq]
    have := odd_le_totient_sq m hm_pos hm_odd
    linarith [Nat.totient_pos.mpr (by omega : 0 < m)]
  · have h2v := pow_two_le_two_mul_totient_sq v hv_pos
    have hm_bound := odd_le_totient_sq m hm_pos hm_odd
    have hsuper := Nat.totient_super_multiplicative (2 ^ v) m
    rw [hn_eq] at hsuper
    have : n = 2 ^ v * m := hn_eq.symm
    calc n = 2 ^ v * m := this
      _ ≤ (2 * (2 ^ v).totient ^ 2) * m.totient ^ 2 := by apply Nat.mul_le_mul h2v hm_bound
      _ = 2 * ((2 ^ v).totient * m.totient) ^ 2 := by ring
      _ ≤ 2 * n.totient ^ 2 := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left hsuper 2


/-- The reciprocal-totient arithmetic function is zero at zero. -/
noncomputable def reciprocalTotient : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n.totient : ℝ), by simp⟩

@[simp] theorem reciprocalTotient_apply (n : ℕ) :
    reciprocalTotient n = 1 / (n.totient : ℝ) := rfl

/-- Elementary divisor majorant for `n / φ(n)`. It follows directly from
`∑_{d|n} φ(d)=n` and the supermultiplicativity of `φ`. -/
theorem ratio_le_divisor_sum (n : ℕ) :
    (n : ℝ) / n.totient ≤ ∑ d ∈ n.divisors, reciprocalTotient d := by
  by_cases hn : n = 0
  · simp [hn]
  have hnφ : (0 : ℝ) < n.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
  calc
    (n : ℝ) / n.totient = (∑ d ∈ n.divisors, (d.totient : ℝ)) / n.totient := by
      rw [← Nat.cast_sum, Nat.sum_totient]
    _ = ∑ d ∈ n.divisors, (d.totient : ℝ) / n.totient := Finset.sum_div _ _ _
    _ ≤ ∑ d ∈ n.divisors, reciprocalTotient (n / d) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdiv : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv)
        (Nat.pos_of_mem_divisors hd)
      have hqφ : (0 : ℝ) < (n / d).totient := by exact_mod_cast Nat.totient_pos.mpr hqpos
      have hsuper := Nat.totient_super_multiplicative d (n / d)
      rw [Nat.mul_div_cancel' hdiv] at hsuper
      have hsuper' : (d.totient : ℝ) * ((n / d).totient : ℝ) ≤ n.totient := by
        exact_mod_cast hsuper
      rw [reciprocalTotient_apply]
      apply (div_le_div_iff₀ hnφ hqφ).2
      simpa using hsuper'
    _ = ∑ d ∈ n.divisors, reciprocalTotient d := Nat.sum_div_divisors n reciprocalTotient


/-- The summable coefficient which dominates the singular factor on average. -/
noncomputable def coefficient (n : ℕ) : ℝ := reciprocalTotient n / (n : ℝ)

theorem coefficient_nonneg (n : ℕ) : 0 ≤ coefficient n := by
  simp only [coefficient, reciprocalTotient_apply]
  positivity

/-- A quantitative pointwise comparison with a convergent `3/2`-series. -/
theorem coefficient_le_pseries (n : ℕ) :
    coefficient n ≤ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hn : n = 0
  · simp [hn, coefficient, reciprocalTotient, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hφpos : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hsq : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by
    exact_mod_cast totient_sq_lower_bound n (Nat.one_le_iff_ne_zero.mpr hn)
  have hs : Real.sqrt (n : ℝ) ≤ 2 * n.totient := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (n.totient : ℝ)]
  have hb : 1 / (n.totient : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
    apply (div_le_div_iff₀ hφpos hspos).2
    simpa using hs
  have heq : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    calc
      (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by norm_num
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hnpos _ _
      _ = (n : ℝ) * Real.sqrt (n : ℝ) := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc
    coefficient n = (1 / (n.totient : ℝ)) / n := rfl
    _ ≤ (2 / Real.sqrt (n : ℝ)) / n := div_le_div_of_nonneg_right hb hnpos.le
    _ = 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by rw [heq]; ring

/-- In particular `∑ 1/(n φ(n))` converges. -/
theorem summable_coefficient : Summable coefficient := by
  have hp : Summable (fun n : ℕ => 2 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    have h := (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).mul_left 2
    simpa [div_eq_mul_inv] using h
  exact hp.of_nonneg_of_le coefficient_nonneg coefficient_le_pseries

/-- The (finite) positive constant controlling both averages below. -/
noncomputable def averageConstant : ℝ := ∑' n : ℕ, coefficient n

theorem averageConstant_pos : 0 < averageConstant := by
  have h := summable_coefficient.le_tsum 1 (fun j _ => coefficient_nonneg j)
  have h1 : coefficient 1 = 1 := by simp [coefficient]
  dsimp [averageConstant]
  linarith


/-- Uniform linear mean bound for the singular factor: `∑_{k≤K} k/φ(k) ≤ C K`. -/
theorem sum_ratio_le (K : ℕ) :
    ∑ k ∈ Finset.Ioc 0 K, (k : ℝ) / k.totient ≤ averageConstant * K := by
  have hpart : (∑ d ∈ Finset.Ioc 0 K, coefficient d) ≤ averageConstant := by
    exact summable_coefficient.sum_le_tsum _ (fun i _ => coefficient_nonneg i)
  calc
    (∑ k ∈ Finset.Ioc 0 K, (k : ℝ) / k.totient) ≤
        ∑ k ∈ Finset.Ioc 0 K, (reciprocalTotient * (ζ : ArithmeticFunction ℝ)) k := by
      apply Finset.sum_le_sum
      intro k _
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      exact ratio_le_divisor_sum k
    _ = ∑ d ∈ Finset.Ioc 0 K, reciprocalTotient d * ((K / d : ℕ) : ℝ) :=
      ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum reciprocalTotient K
    _ ≤ ∑ d ∈ Finset.Ioc 0 K, (K : ℝ) * coefficient d := by
      apply Finset.sum_le_sum
      intro d hd
      have hrec : 0 ≤ reciprocalTotient d := by simp only [reciprocalTotient_apply]; positivity
      have hdiv : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) / d := Nat.cast_div_le
      calc
        reciprocalTotient d * ((K / d : ℕ) : ℝ) ≤
            reciprocalTotient d * ((K : ℝ) / d) := mul_le_mul_of_nonneg_left hdiv hrec
        _ = (K : ℝ) * coefficient d := by dsimp [coefficient]; ring
    _ = (K : ℝ) * ∑ d ∈ Finset.Ioc 0 K, coefficient d := (Finset.mul_sum ..).symm
    _ ≤ (K : ℝ) * averageConstant := mul_le_mul_of_nonneg_left hpart (by positivity)
    _ = averageConstant * K := by ring


/-- Arithmetic function version of `1/(n φ(n))`. -/
noncomputable def coefficientAF : ArithmeticFunction ℝ :=
  reciprocalTotient.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

@[simp] theorem coefficientAF_apply (n : ℕ) : coefficientAF n = coefficient n := by
  simp [coefficientAF, coefficient, ArithmeticFunction.pdiv_apply]

/-- The reciprocal natural function, with value zero at zero. -/
noncomputable def reciprocalNatAF : ArithmeticFunction ℝ :=
  (ζ : ArithmeticFunction ℝ).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

@[simp] theorem reciprocalNatAF_apply (n : ℕ) : reciprocalNatAF n = 1 / (n : ℝ) := by
  by_cases hn : n = 0
  · simp [reciprocalNatAF, hn]
  · simp [reciprocalNatAF, hn, ArithmeticFunction.pdiv_apply, ArithmeticFunction.zeta_apply]

/-- Distributing the factor `1/n` over the divisor majorant yields the
Dirichlet convolution needed for harmonic summation. -/
theorem weighted_divisor_sum_identity (n : ℕ) :
    (coefficientAF * reciprocalNatAF) n =
      (∑ d ∈ n.divisors, reciprocalTotient d) / (n : ℝ) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => coefficientAF a * reciprocalNatAF b),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv : d ∣ n := Nat.dvd_of_mem_divisors hd
  have heq : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [coefficientAF_apply, reciprocalNatAF_apply, ← heq]
  dsimp [coefficient]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Harmonic mean of the singular factor, in the form needed after summing
prime-pair estimates: `∑_{k≤K} 1/φ(k) ≤ C(1 + log K)`. -/
theorem sum_reciprocal_totient_le (K : ℕ) :
    ∑ k ∈ Finset.Ioc 0 K, 1 / (k.totient : ℝ) ≤
      averageConstant * (1 + Real.log K) := by
  have hpart : (∑ d ∈ Finset.Ioc 0 K, coefficient d) ≤ averageConstant := by
    exact summable_coefficient.sum_le_tsum _ (fun i _ => coefficient_nonneg i)
  let H : ℝ := ∑ m ∈ Finset.Ioc 0 K, 1 / (m : ℝ)
  have hH0 : 0 ≤ H := by
    dsimp [H]
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hH : H = (harmonic K : ℝ) := by
    have hI : Finset.Ioc 0 K = Finset.Icc 1 K := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    dsimp [H]
    rw [hI, harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  have hHbound : H ≤ 1 + Real.log K := by rw [hH]; exact harmonic_le_one_add_log K
  calc
    (∑ k ∈ Finset.Ioc 0 K, 1 / (k.totient : ℝ)) ≤
        ∑ k ∈ Finset.Ioc 0 K, (coefficientAF * reciprocalNatAF) k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkpos : (0 : ℝ) < k := by
        exact_mod_cast (Finset.mem_Ioc.mp hk).1
      rw [weighted_divisor_sum_identity]
      have h := div_le_div_of_nonneg_right (ratio_le_divisor_sum k) hkpos.le
      have heq : ((k : ℝ) / k.totient) / k = 1 / (k.totient : ℝ) := by
        field_simp
      simpa only [heq] using h
    _ = ∑ d ∈ Finset.Ioc 0 K, coefficient d *
        (∑ m ∈ Finset.Ioc 0 (K / d), 1 / (m : ℝ)) := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      simp only [coefficientAF_apply, reciprocalNatAF_apply]
    _ ≤ ∑ d ∈ Finset.Ioc 0 K, coefficient d * H := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg d)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Ioc_subset_Ioc_right (Nat.div_le_self K d)
      · intro i _ _; positivity
    _ = (∑ d ∈ Finset.Ioc 0 K, coefficient d) * H := (Finset.sum_mul ..).symm
    _ ≤ averageConstant * H := mul_le_mul_of_nonneg_right hpart hH0
    _ ≤ averageConstant * (1 + Real.log K) :=
      mul_le_mul_of_nonneg_left hHbound (le_of_lt averageConstant_pos)

/-- A single positive constant works for both uniform estimates. -/
theorem exists_mean_bounds : ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
    (∑ k ∈ Finset.Ioc 0 K, (k : ℝ) / k.totient ≤ C * K) ∧
    (∑ k ∈ Finset.Ioc 0 K, 1 / (k.totient : ℝ) ≤ C * (1 + Real.log K)) :=
  ⟨averageConstant, averageConstant_pos, fun K => ⟨sum_ratio_le K, sum_reciprocal_totient_le K⟩⟩


/-- The `3/2`-series is at most three: its tail after the first nonzero
term is bounded by the elementary integral `∫₁^∞ t^(-3/2) dt = 2`. -/
theorem pseries_three_halves_le_three :
    (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  let f : ℝ → ℝ := fun t => t ^ (-(3 / 2 : ℝ))
  have hanti : AntitoneOn f (Set.Ici 1) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by simpa only [Set.mem_Ici] using (lt_of_lt_of_le
      (show (0 : ℝ) < 1 by norm_num) hx)) hxy (by norm_num)
  have hint : MeasureTheory.IntegrableOn f (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hnonneg : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ f t := by
    intro t ht
    have ht' : (1 : ℝ) < t := ht
    exact Real.rpow_nonneg (by linarith) _
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := f) 1 (by simpa using hanti)
    (by simpa using hint) (by simpa using hnonneg)
  have hintegral : (∫ t in Set.Ioi (1 : ℝ), f t) = 2 := by
    dsimp [f]
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  simp only [Nat.cast_one] at htail
  rw [hintegral] at htail
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hdecomp := hsum.sum_add_tsum_nat_add 2
  have hfirst : (∑ i ∈ Finset.range 2, (i : ℝ) ^ (-(3 / 2 : ℝ))) = 1 := by
    norm_num [Finset.sum_range_succ, Real.zero_rpow (by norm_num : (-(3 / 2 : ℝ)) ≠ 0)]
  rw [hfirst] at hdecomp
  have htail' : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
    simpa [f, Nat.add_assoc] using htail
  linarith

/-- The constant in both mean estimates can be taken to be six. -/
theorem averageConstant_le_six : averageConstant ≤ 6 := by
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hs : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hbound : ∀ n : ℕ, coefficient n ≤ 2 * f n := by
    intro n
    have h := coefficient_le_pseries n
    simpa [f, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv] using h
  have htsum := summable_coefficient.tsum_le_tsum hbound (hs.mul_left 2)
  have hsum : (∑' n : ℕ, 2 * f n) = 2 * ∑' n : ℕ, f n := hs.tsum_mul_left 2
  rw [hsum] at htsum
  have hp := pseries_three_halves_le_three
  dsimp [averageConstant, f] at *
  linarith

/-- Explicit constant form of the unweighted mean bound. -/
theorem sum_ratio_le_six (K : ℕ) :
    ∑ k ∈ Finset.Ioc 0 K, (k : ℝ) / k.totient ≤ 6 * K := by
  exact (sum_ratio_le K).trans (mul_le_mul_of_nonneg_right averageConstant_le_six (by positivity))

/-- Explicit constant form of the harmonic mean bound. -/
theorem sum_reciprocal_totient_le_six (K : ℕ) :
    ∑ k ∈ Finset.Ioc 0 K, 1 / (k.totient : ℝ) ≤ 6 * (1 + Real.log K) := by
  have hlog : 0 ≤ 1 + Real.log K := by
    by_cases hK : K = 0
    · simp [hK]
    · have : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
      have := Real.log_nonneg this
      linarith
  exact (sum_reciprocal_totient_le K).trans
    (mul_le_mul_of_nonneg_right averageConstant_le_six hlog)

#print axioms Erdos821.TotientAverage.totient_sq_lower_bound
#print axioms Erdos821.TotientAverage.ratio_le_divisor_sum
#print axioms Erdos821.TotientAverage.summable_coefficient
#print axioms Erdos821.TotientAverage.sum_ratio_le
#print axioms Erdos821.TotientAverage.sum_reciprocal_totient_le
#print axioms Erdos821.TotientAverage.exists_mean_bounds
#print axioms Erdos821.TotientAverage.pseries_three_halves_le_three
#print axioms Erdos821.TotientAverage.averageConstant_le_six
#print axioms Erdos821.TotientAverage.sum_ratio_le_six
#print axioms Erdos821.TotientAverage.sum_reciprocal_totient_le_six


end Erdos821.TotientAverage
