import Submission.Erdos975PowerExceptional975
import Submission.Erdos975PowerThreshold975
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform root sparsity and a CRT barrier

This file investigates growing congruence moduli for admissible integral
polynomials.  It uses neither admitted declaration in `Submission.Spec`.
The estimates concern congruence-selected divisor mass, not the existence
of the full divisor-sum limit.
-/

open Polynomial Finset Filter Asymptotics
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975CRTBarrier

open Erdos975Landreau975 Erdos975WeightedSieve975 Erdos975PowerExceptional975
  Erdos975SourceAudit Erdos975DivisorMoments975

/-- The root count has arbitrarily small polynomial growth.  First we record
an integer-power form which follows from the root majorant and a harmonic
moment estimate for the usual divisor function. -/
theorem root_power_eventually_le_square (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (t : ℕ) :
    ∀ᶠ q : ℕ in atTop, (polynomialRootCoeff f q) ^ t ≤ (q : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hroot⟩ :=
    Erdos975RootMajorant975.rootCoeff_le_tau_pow_of_irreducible f hfdeg hirr
  filter_upwards [Erdos975PowerThreshold975.polylog_pow_eventually_le_nat (2 ^ (C * t)),
    eventually_ge_atTop (1 : ℕ)] with q hlog hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hterm : ((tau q : ℝ) ^ (C * t)) / (q : ℝ) ≤
      (1 + Real.log (q : ℝ)) ^ (2 ^ (C * t)) := by
    have hs : ((tau q : ℝ) ^ (C * t)) / (q : ℝ) ≤
        ∑ n ∈ Ioc 0 q, ((tau n : ℝ) ^ (C * t)) / (n : ℝ) := by
      apply Finset.single_le_sum (s := Ioc 0 q)
        (f := fun n : ℕ ↦ ((tau n : ℝ) ^ (C * t)) / (n : ℝ))
      · intro n hn
        positivity
      · exact Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
    exact hs.trans (harmonic_tau_moment_le (C * t) q hq)
  have htau : (tau q : ℝ) ^ (C * t) ≤ (q : ℝ) ^ 2 := by
    have hh := (div_le_iff₀ hqpos).mp (hterm.trans hlog)
    nlinarith
  have hρ : 0 ≤ polynomialRootCoeff f q :=
    Erdos975LocalCorrection.polynomialRootCoeff_nonneg f q
  calc
    (polynomialRootCoeff f q) ^ t ≤ ((tau q : ℝ) ^ C) ^ t :=
      pow_le_pow_left₀ hρ (by simpa only [Nat.cast_pow] using hroot q) t
    _ = (tau q : ℝ) ^ (C * t) := by rw [pow_mul]
    _ ≤ (q : ℝ) ^ 2 := htau

/-- For every fixed `ε > 0`, the number of roots modulo `q` is eventually
at most `q^ε`, uniformly in the modulus, including bad and fixed primes. -/
theorem root_eventually_le_rpow (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, polynomialRootCoeff f q ≤ (q : ℝ) ^ ε := by
  obtain ⟨t, ht⟩ := exists_nat_gt (2 / ε)
  have htR : (0 : ℝ) < t := by
    have : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
    linarith
  have htwo : (2 : ℝ) ≤ ε * (t : ℝ) := by
    have h := (div_lt_iff₀ hε).mp ht
    nlinarith
  filter_upwards [root_power_eventually_le_square f hfdeg hirr t,
    eventually_ge_atTop (1 : ℕ)] with q hp hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hρ : 0 ≤ polynomialRootCoeff f q :=
    Erdos975LocalCorrection.polynomialRootCoeff_nonneg f q
  have hrpow : (0 : ℝ) ≤ (q : ℝ) ^ ε := Real.rpow_nonneg (by positivity) ε
  have hpow : (polynomialRootCoeff f q) ^ (t : ℝ) ≤ ((q : ℝ) ^ ε) ^ (t : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    calc
      _ ≤ (q : ℝ) ^ 2 := hp
      _ = (q : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (q : ℝ) 2).symm
      _ ≤ (q : ℝ) ^ (ε * (t : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1 htwo
      _ = ((q : ℝ) ^ ε) ^ t := Real.rpow_mul_natCast (by positivity) ε t
  exact (Real.rpow_le_rpow_iff hρ hrpow htR).mp hpow

/-- Divisor weight on positive inputs for which `q` divides the integer value.
The summand uses exactly the specification's natural truncation. -/
noncomputable def congruenceMass (f : ℤ[X]) (q N : ℕ) : ℝ :=
  ∑ n ∈ rootInputs f q N, (tau (value f n) : ℝ)

theorem congruenceMass_nonneg (f : ℤ[X]) (q N : ℕ) :
    0 ≤ congruenceMass f q N := by
  unfold congruenceMass
  positivity

/-- For any modulus, finite Cauchy--Schwarz and exact periodic counting give
an upper bound in terms of the root coefficient and the second moment. -/
theorem congruenceMass_sq_le (f : ℤ[X]) (q N : ℕ) (hq : 0 < q) :
    (congruenceMass f q N) ^ 2 ≤
      polynomialRootCoeff f q * ((N : ℝ) / q + 1) * divisorMoment f 2 N := by
  have hs : rootInputs f q N ⊆ Ioc 0 N := Finset.filter_subset _ _
  have hcs := Erdos975ExceptionalSets975.square_sum_le_card_mul_second_moment
    (rootInputs f q N) (Ioc 0 N) (fun n ↦ (tau (value f n) : ℝ)) hs
  change (congruenceMass f q N) ^ 2 ≤
    ((rootInputs f q N).card : ℝ) * divisorMoment f 2 N at hcs
  rw [rootInputs_card_eq_rootCount] at hcs
  have hnonneg : 0 ≤ divisorMoment f 2 N := by
    unfold divisorMoment
    positivity
  exact hcs.trans (mul_le_mul_of_nonneg_right (rootCount_le f q N hq) hnonneg)

/-- If a modulus is larger than the largest possible positive value, the
weighted congruence mass is exactly zero, even if `f` takes zero or negative
values. -/
theorem congruenceMass_eq_zero_of_modulus_large (f : ℤ[X]) (N q : ℕ)
    (hN : 2 ≤ N) (hq : N ^ Erdos975PolynomialCutoff975.coefficientPower f < q) :
    congruenceMass f q N = 0 := by
  classical
  unfold congruenceMass
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
  have hnle : n ≤ N := (Finset.mem_Ioc.mp hnI).2
  have hsize := Erdos975PolynomialCutoff975.value_le_cutoff_pow f N n hN hnle
  by_cases hz : value f n = 0
  · simp [hz, tau]
  · have hvalpos : 0 < value f n := Nat.pos_of_ne_zero hz
    have hevalnonneg : 0 ≤ f.eval (n : ℤ) := by
      by_contra h
      have hh : f.eval (n : ℤ) ≤ 0 := by omega
      exact hz (by simpa [value] using Int.toNat_of_nonpos hh)
    have heval : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) := by
      simpa [value] using Int.toNat_of_nonneg hevalnonneg
    have hdvd' : q ∣ value f n := by
      apply Int.natCast_dvd_natCast.mp
      rw [heval]
      exact hdvd
    have hle : q ≤ value f n := Nat.le_of_dvd hvalpos hdvd'
    omega

/-- Any fixed power of `1+log N` is eventually less than half any fixed
positive power of `N`. -/
theorem two_polylog_le_rpow_eventually (L : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, 2 * (1 + Real.log (N : ℝ)) ^ L ≤ (N : ℝ) ^ η := by
  have hlittle : (fun x : ℝ ↦ (Real.log x) ^ L) =o[atTop]
      (fun x : ℝ ↦ x ^ η) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (L : ℝ) hη)
  have hb : ∀ᶠ x : ℝ in atTop,
      ((2 ^ (L + 1) : ℕ) : ℝ) * ‖(Real.log x) ^ L‖ ≤ ‖x ^ η‖ :=
    (Asymptotics.isLittleO_iff_nat_mul_le'.mp hlittle) (2 ^ (L + 1))
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hnat, hlog, eventually_ge_atTop (1 : ℕ)] with N hb hlog hN
  have hlog0 : 0 ≤ Real.log (N : ℝ) := by linarith
  have hrpow : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (by positivity) η
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0 _),
    Real.norm_eq_abs, abs_of_nonneg hrpow] at hb
  have hL : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
  calc
    2 * (1 + Real.log (N : ℝ)) ^ L ≤
        2 * (2 * Real.log (N : ℝ)) ^ L := by
      gcongr
    _ = ((2 ^ (L + 1) : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ L := by
      simp only [mul_pow, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ (N : ℝ) ^ η := hb

/-- A single growing congruence modulus cannot carry main-scale divisor mass.
The estimate is uniform in the choice of modulus, including arbitrary CRT
products and prime powers.  It permits any fixed inverse-logarithmic saving,
without requiring positivity or monicity of the polynomial. -/
theorem congruenceMass_polylog_saving (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (N : ℝ) ^ δ ≤ (q : ℝ) →
      congruenceMass f q N ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  obtain ⟨A, hA, L, hdiscard⟩ :=
    Erdos975ExceptionalSets975.discard_sparse_irreducible_exceptional_set
      f hfdeg hirr (M + 1)
  let D : ℕ := Erdos975PolynomialCutoff975.coefficientPower f + 1
  let η : ℝ := min δ 1 / 4
  let ε : ℝ := η / ((D : ℝ) + 1)
  have hmin : (0 : ℝ) < min δ 1 := lt_min hδ (by norm_num)
  have hη : 0 < η := by dsimp [η]; positivity
  have htwoδ : η + η ≤ δ := by
    have h := min_le_left δ (1 : ℝ)
    dsimp [η]
    linarith
  have htwo1 : η + η ≤ 1 := by
    have h := min_le_right δ (1 : ℝ)
    dsimp [η]
    linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hDe : (D : ℝ) * ε ≤ η := by
    have hden : 0 < (D : ℝ) + 1 := by positivity
    have hh : (D : ℝ) * η / ((D : ℝ) + 1) ≤ η :=
      (div_le_iff₀ hden).2 (by nlinarith)
    simpa only [ε, mul_div_assoc] using hh
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    (root_eventually_le_rpow f hfdeg hirr ε hε)
  have hqbig : ∀ᶠ N : ℕ in atTop, (Q₀ : ℝ) ≤ (N : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (Q₀ : ℝ))
  have hlogbig : ∀ᶠ N : ℕ in atTop, A ≤ 1 + Real.log (N : ℝ) := by
    have h := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop A
    filter_upwards [h] with N hN
    change A ≤ Real.log (N : ℝ) at hN
    linarith
  filter_upwards [two_polylog_le_rpow_eventually L η hη, hqbig, hlogbig,
    eventually_ge_atTop (2 : ℕ)] with N hpoly hqbig hlogbig hN
  intro q hq
  let B : ℝ := 1 + Real.log (N : ℝ)
  let Y : ℝ := B ^ L
  let Z : ℝ := (N : ℝ) ^ η
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hBpos : 0 < B := by dsimp [B]; linarith
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  have hZpos : 0 < Z := Real.rpow_pos_of_pos hNpos η
  have hqposR : (0 : ℝ) < q := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos δ) hq
  have hqpos : 0 < q := by exact_mod_cast hqposR
  by_cases hqsize : q ≤ N ^ Erdos975PolynomialCutoff975.coefficientPower f
  · have hqD : q ≤ N ^ D := by
      calc
        q ≤ N ^ Erdos975PolynomialCutoff975.coefficientPower f := hqsize
        _ ≤ N ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
    have hqDreal : (q : ℝ) ≤ (N : ℝ) ^ D := by exact_mod_cast hqD
    have hQ₀q : Q₀ ≤ q := by
      exact_mod_cast (le_trans hqbig hq)
    have hρ : 0 ≤ polynomialRootCoeff f q :=
      Erdos975LocalCorrection.polynomialRootCoeff_nonneg f q
    have hρZ : polynomialRootCoeff f q ≤ Z := by
      calc
        polynomialRootCoeff f q ≤ (q : ℝ) ^ ε := hQ₀ q hQ₀q
        _ ≤ ((N : ℝ) ^ D) ^ ε :=
          Real.rpow_le_rpow (Nat.cast_nonneg q) hqDreal hε.le
        _ = ((N : ℝ) ^ (D : ℝ)) ^ ε := by rw [Real.rpow_natCast]
        _ = (N : ℝ) ^ ((D : ℝ) * ε) :=
          (Real.rpow_mul (Nat.cast_nonneg N) _ _).symm
        _ ≤ Z := Real.rpow_le_rpow_of_exponent_le hN1 hDe
    have hZZ : Z * Z = (N : ℝ) ^ (η + η) := by
      dsimp [Z]
      exact (Real.rpow_add hNpos η η).symm
    have hZZq : Z * Z ≤ (q : ℝ) := by
      rw [hZZ]
      exact (Real.rpow_le_rpow_of_exponent_le hN1 htwoδ).trans hq
    have hZZN : Z * Z ≤ (N : ℝ) := by
      rw [hZZ]
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hN1 htwo1)
    have htwoρ : 2 * polynomialRootCoeff f q * Y ≤ Z * Z := by
      have h₁ := mul_le_mul_of_nonneg_right hρZ hYpos.le
      have h₂ := mul_le_mul_of_nonneg_left hpoly hZpos.le
      change 2 * Y ≤ Z at hpoly
      change Z * (2 * Y) ≤ Z * Z at h₂
      nlinarith
    have hhalfq : polynomialRootCoeff f q * Y / (q : ℝ) ≤ (1 : ℝ) / 2 := by
      apply (div_le_iff₀ hqposR).2
      nlinarith [htwoρ.trans hZZq]
    have hhalfN : polynomialRootCoeff f q * Y ≤ (N : ℝ) / 2 := by
      nlinarith [htwoρ.trans hZZN]
    have hNterm : (N : ℝ) * (polynomialRootCoeff f q * Y / (q : ℝ)) ≤
        (N : ℝ) / 2 := by
      have hh := mul_le_mul_of_nonneg_left hhalfq hNpos.le
      nlinarith
    have htotal : (polynomialRootCoeff f q * ((N : ℝ) / q + 1)) * Y ≤ N := by
      have heq : (polynomialRootCoeff f q * ((N : ℝ) / q + 1)) * Y =
          (N : ℝ) * (polynomialRootCoeff f q * Y / (q : ℝ)) +
            polynomialRootCoeff f q * Y := by ring
      rw [heq]
      linarith
    have hc : ((rootInputs f q N).card : ℝ) ≤
        polynomialRootCoeff f q * ((N : ℝ) / q + 1) := by
      rw [rootInputs_card_eq_rootCount]
      exact rootCount_le f q N hqpos
    have hcard : ((rootInputs f q N).card : ℝ) ≤ (N : ℝ) / B ^ L := by
      apply (le_div_iff₀ (pow_pos hBpos L)).2
      change ((rootInputs f q N).card : ℝ) * Y ≤ (N : ℝ)
      exact (mul_le_mul_of_nonneg_right hc hYpos.le).trans htotal
    have hsub : rootInputs f q N ⊆ Ioc 0 N := Finset.filter_subset _ _
    have hmass : congruenceMass f q N ≤ A * (N : ℝ) / B ^ (M + 1) :=
      hdiscard N hN (rootInputs f q N) hsub hcard
    have hAN : A * (N : ℝ) / B ≤ (N : ℝ) := by
      apply (div_le_iff₀ hBpos).2
      simpa only [B, mul_comm] using mul_le_mul_of_nonneg_right hlogbig hNpos.le
    calc
      congruenceMass f q N ≤ A * (N : ℝ) / B ^ (M + 1) := hmass
      _ = (A * (N : ℝ) / B) / B ^ M := by
        rw [pow_succ]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (N : ℝ) / B ^ M := div_le_div_of_nonneg_right hAN (by positivity)
  · have hz := congruenceMass_eq_zero_of_modulus_large f N q hN (by omega)
    rw [hz]
    positivity

/-- The same root inputs with the zero-weight terms removed. -/
noncomputable def activeRootInputs (f : ℤ[X]) (q N : ℕ) : Finset ℕ := by
  classical
  exact (rootInputs f q N).filter (fun n ↦ value f n ≠ 0)

theorem activeRootInputs_subset (f : ℤ[X]) (q N : ℕ) :
    activeRootInputs f q N ⊆ rootInputs f q N := Finset.filter_subset _ _

theorem activeRootInputs_empty_of_modulus_large (f : ℤ[X]) (N q : ℕ)
    (hN : 2 ≤ N) (hq : N ^ Erdos975PolynomialCutoff975.coefficientPower f < q) :
    activeRootInputs f q N = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hnroot, hnval⟩ := Finset.mem_filter.mp hn
  have hposNat : 0 < tau (value f n) := by
    unfold tau
    exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hnval⟩
  have hpos : (0 : ℝ) < (tau (value f n) : ℝ) := by exact_mod_cast hposNat
  have hterm : (tau (value f n) : ℝ) ≤ congruenceMass f q N := by
    unfold congruenceMass
    apply Finset.single_le_sum (s := rootInputs f q N)
      (f := fun j : ℕ ↦ (tau (value f j) : ℝ))
    · intro j hj
      positivity
    · exact hnroot
  rw [congruenceMass_eq_zero_of_modulus_large f N q hN hq] at hterm
  linarith

/-- Uniform root sparsity on every polynomial-scale modulus.  The exponent
`η` may be arbitrarily small; the estimate is uniform in `q`, even for
products of arbitrarily many prime powers. -/
theorem activeRootInputs_card_uniform (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (N : ℝ) ^ δ ≤ (q : ℝ) →
      ((activeRootInputs f q N).card : ℝ) ≤
        (N : ℝ) ^ η * ((N : ℝ) / (N : ℝ) ^ δ + 1) := by
  let D : ℕ := Erdos975PolynomialCutoff975.coefficientPower f + 1
  let ε : ℝ := η / ((D : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hDe : (D : ℝ) * ε ≤ η := by
    have hden : 0 < (D : ℝ) + 1 := by positivity
    have hh : (D : ℝ) * η / ((D : ℝ) + 1) ≤ η :=
      (div_le_iff₀ hden).2 (by nlinarith)
    simpa only [ε, mul_div_assoc] using hh
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    (root_eventually_le_rpow f hfdeg hirr ε hε)
  have hqbig : ∀ᶠ N : ℕ in atTop, (Q₀ : ℝ) ≤ (N : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (Q₀ : ℝ))
  filter_upwards [hqbig, eventually_ge_atTop (2 : ℕ)] with N hqbig hN
  intro q hq
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNδ : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  have hqposR : (0 : ℝ) < q := lt_of_lt_of_le hNδ hq
  have hqpos : 0 < q := by exact_mod_cast hqposR
  have hZ : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (by positivity) η
  by_cases hqsize : q ≤ N ^ Erdos975PolynomialCutoff975.coefficientPower f
  · have hqD : q ≤ N ^ D := by
      calc
        q ≤ N ^ Erdos975PolynomialCutoff975.coefficientPower f := hqsize
        _ ≤ N ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
    have hqDreal : (q : ℝ) ≤ (N : ℝ) ^ D := by exact_mod_cast hqD
    have hQ₀q : Q₀ ≤ q := by exact_mod_cast (le_trans hqbig hq)
    have hρ : 0 ≤ polynomialRootCoeff f q :=
      Erdos975LocalCorrection.polynomialRootCoeff_nonneg f q
    have hρZ : polynomialRootCoeff f q ≤ (N : ℝ) ^ η := by
      calc
        polynomialRootCoeff f q ≤ (q : ℝ) ^ ε := hQ₀ q hQ₀q
        _ ≤ ((N : ℝ) ^ D) ^ ε :=
          Real.rpow_le_rpow (Nat.cast_nonneg q) hqDreal hε.le
        _ = ((N : ℝ) ^ (D : ℝ)) ^ ε := by rw [Real.rpow_natCast]
        _ = (N : ℝ) ^ ((D : ℝ) * ε) :=
          (Real.rpow_mul (Nat.cast_nonneg N) _ _).symm
        _ ≤ (N : ℝ) ^ η := Real.rpow_le_rpow_of_exponent_le hN1 hDe
    have hcard : ((activeRootInputs f q N).card : ℝ) ≤
        polynomialRootCoeff f q * ((N : ℝ) / q + 1) := by
      calc
        _ ≤ ((rootInputs f q N).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (activeRootInputs_subset f q N)
        _ = rootCount f q N := rootInputs_card_eq_rootCount f q N
        _ ≤ _ := rootCount_le f q N hqpos
    have hdiv : (N : ℝ) / q ≤ (N : ℝ) / (N : ℝ) ^ δ :=
      div_le_div_of_nonneg_left hNpos.le hNδ hq
    calc
      _ ≤ polynomialRootCoeff f q * ((N : ℝ) / q + 1) := hcard
      _ ≤ (N : ℝ) ^ η * ((N : ℝ) / q + 1) := by gcongr
      _ ≤ (N : ℝ) ^ η * ((N : ℝ) / (N : ℝ) ^ δ + 1) := by gcongr
  · rw [activeRootInputs_empty_of_modulus_large f N q hN (by omega)]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- A uniform cardinality estimate down to arbitrarily slowly growing
moduli.  The active-set convention removes evaluations whose divisor weight
is zero, and allows moduli larger than all polynomial values. -/
theorem activeRootInputs_uniform_sqrt (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ Q₀ : ℕ, ∀ N : ℕ, 2 ≤ N → ∀ q : ℕ, Q₀ ≤ q →
      ((activeRootInputs f q N).card : ℝ) ≤
        (N : ℝ) / Real.sqrt (q : ℝ) + Real.sqrt (N : ℝ) := by
  let D : ℕ := Erdos975PolynomialCutoff975.coefficientPower f + 1
  let ε : ℝ := 1 / (2 * ((D : ℝ) + 1))
  have hDpos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεtwo : ε + ε ≤ 1 := by
    dsimp [ε]
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have hh : (2 : ℝ) / (2 * ((D : ℝ) + 1)) ≤ 1 :=
      (div_le_iff₀ hden).2 (by nlinarith)
    convert hh using 1; ring
  have hDεtwo : (D : ℝ) * ε + (D : ℝ) * ε ≤ 1 := by
    dsimp [ε]
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have hh : (2 * (D : ℝ)) / (2 * ((D : ℝ) + 1)) ≤ 1 :=
      (div_le_iff₀ hden).2 (by nlinarith)
    convert hh using 1; ring
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp
    (root_eventually_le_rpow f hfdeg hirr ε hε)
  refine ⟨max Q 1, ?_⟩
  intro N hN q hq
  have hqQ : Q ≤ q := le_trans (le_max_left _ _) hq
  have hqpos : 0 < q := by have := le_trans (le_max_right Q 1) hq; omega
  have hqposR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  by_cases hqsize : q ≤ N ^ Erdos975PolynomialCutoff975.coefficientPower f
  · have hqD : q ≤ N ^ D := by
      calc
        q ≤ N ^ Erdos975PolynomialCutoff975.coefficientPower f := hqsize
        _ ≤ N ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
    have hqDreal : (q : ℝ) ≤ (N : ℝ) ^ D := by exact_mod_cast hqD
    have hρ : 0 ≤ polynomialRootCoeff f q :=
      Erdos975LocalCorrection.polynomialRootCoeff_nonneg f q
    have hρq : polynomialRootCoeff f q ≤ (q : ℝ) ^ ε := hQ q hqQ
    have hρN : polynomialRootCoeff f q ≤ (N : ℝ) ^ ((D : ℝ) * ε) := by
      calc
        polynomialRootCoeff f q ≤ (q : ℝ) ^ ε := hρq
        _ ≤ ((N : ℝ) ^ D) ^ ε :=
          Real.rpow_le_rpow (Nat.cast_nonneg q) hqDreal hε.le
        _ = ((N : ℝ) ^ (D : ℝ)) ^ ε := by rw [Real.rpow_natCast]
        _ = (N : ℝ) ^ ((D : ℝ) * ε) :=
          (Real.rpow_mul (Nat.cast_nonneg N) _ _).symm
    have hρsq_q : (polynomialRootCoeff f q) ^ 2 ≤ (q : ℝ) := by
      calc
        _ ≤ ((q : ℝ) ^ ε) ^ 2 := pow_le_pow_left₀ hρ hρq 2
        _ = (q : ℝ) ^ (ε + ε) := by
          simpa only [pow_two] using (Real.rpow_add hqposR ε ε).symm
        _ ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 hεtwo
        _ = (q : ℝ) := Real.rpow_one _
    have hρsq_N : (polynomialRootCoeff f q) ^ 2 ≤ (N : ℝ) := by
      calc
        _ ≤ ((N : ℝ) ^ ((D : ℝ) * ε)) ^ 2 := pow_le_pow_left₀ hρ hρN 2
        _ = (N : ℝ) ^ ((D : ℝ) * ε + (D : ℝ) * ε) := by
          simpa only [pow_two] using (Real.rpow_add hNpos ((D : ℝ) * ε) ((D : ℝ) * ε)).symm
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hDεtwo
        _ = (N : ℝ) := Real.rpow_one _
    have hρsqrtq : polynomialRootCoeff f q ≤ Real.sqrt (q : ℝ) :=
      (Real.le_sqrt hρ (Nat.cast_nonneg q)).2 hρsq_q
    have hρsqrtN : polynomialRootCoeff f q ≤ Real.sqrt (N : ℝ) :=
      (Real.le_sqrt hρ (Nat.cast_nonneg N)).2 hρsq_N
    have hq_sqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqposR
    have hc : ((activeRootInputs f q N).card : ℝ) ≤
        polynomialRootCoeff f q * ((N : ℝ) / q + 1) := by
      calc
        _ ≤ ((rootInputs f q N).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (activeRootInputs_subset f q N)
        _ = rootCount f q N := rootInputs_card_eq_rootCount f q N
        _ ≤ _ := rootCount_le f q N hqpos
    calc
      _ ≤ polynomialRootCoeff f q * ((N : ℝ) / q + 1) := hc
      _ = polynomialRootCoeff f q * ((N : ℝ) / q) + polynomialRootCoeff f q := by ring
      _ ≤ Real.sqrt (q : ℝ) * ((N : ℝ) / q) + Real.sqrt (N : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hρsqrtq (by positivity)) hρsqrtN
      _ = (N : ℝ) / Real.sqrt (q : ℝ) + Real.sqrt (N : ℝ) := by
        congr 1
        field_simp
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]
  · rw [activeRootInputs_empty_of_modulus_large f N q hN (by omega)]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- A single modulus tending to infinity, however slowly, can select only
a vanishing fraction of the positive-weight inputs.  This is an unweighted
cardinality conclusion; it does not assert a bound on the corresponding
`τ`-weighted fraction for arbitrarily slowly growing moduli. -/
theorem activeRootInputs_density_tendsto_zero (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (q : ℕ → ℕ)
    (hq : Tendsto q atTop atTop) :
    Tendsto (fun N : ℕ ↦ ((activeRootInputs f (q N) N).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨Q₀, hbound⟩ := activeRootInputs_uniform_sqrt f hfdeg hirr
  have hqR : Tendsto (fun N : ℕ ↦ (q N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hq
  have hNR : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hqinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (q N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hqR)
  have hNinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hNR)
  have hupper : Tendsto
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (q N : ℝ) + 1 / Real.sqrt (N : ℝ))
      atTop (𝓝 0) := by simpa using hqinv.add hNinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [hq.eventually (eventually_ge_atTop Q₀),
      hq.eventually (eventually_ge_atTop (1 : ℕ)), eventually_ge_atTop (2 : ℕ)] with N hQ hq1 hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hqpos : (0 : ℝ) < q N := by exact_mod_cast (by omega : 0 < q N)
    have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsqpos : 0 < Real.sqrt (q N : ℝ) := Real.sqrt_pos.mpr hqpos
    have hc := hbound N hN (q N) hQ
    calc
      ((activeRootInputs f (q N) N).card : ℝ) / (N : ℝ) ≤
          ((N : ℝ) / Real.sqrt (q N : ℝ) + Real.sqrt (N : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hc hNpos.le
      _ = (1 : ℝ) / Real.sqrt (q N : ℝ) + 1 / Real.sqrt (N : ℝ) := by
        field_simp
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]

/-- For any desired logarithmic sparsity exponent, all sufficiently large
polylogarithmic moduli have a uniformly sparse active root set.  This also
covers moduli much smaller than every positive power of `N`. -/
theorem activeRootInputs_card_polylog (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (j : ℕ) :
    ∃ R : ℕ, ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
      (1 + Real.log (N : ℝ)) ^ R ≤ (q : ℝ) →
      ((activeRootInputs f q N).card : ℝ) ≤
        (N : ℝ) / (1 + Real.log (N : ℝ)) ^ j := by
  let D : ℕ := Erdos975PolynomialCutoff975.coefficientPower f + 1
  let ε : ℝ := 1 / (2 * ((D : ℝ) + 1))
  have hDpos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεtwo : ε + ε ≤ 1 := by
    dsimp [ε]
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have hh : (2 : ℝ) / (2 * ((D : ℝ) + 1)) ≤ 1 :=
      (div_le_iff₀ hden).2 (by nlinarith)
    convert hh using 1; ring
  have hDεtwo : (D : ℝ) * ε + (D : ℝ) * ε ≤ 1 := by
    dsimp [ε]
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have hh : (2 * (D : ℝ)) / (2 * ((D : ℝ) + 1)) ≤ 1 :=
      (div_le_iff₀ hden).2 (by nlinarith)
    convert hh using 1; ring
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    (root_eventually_le_rpow f hfdeg hirr ε hε)
  let R : ℕ := 2 * (j + 1)
  refine ⟨R, ?_⟩
  have hlogbig : ∀ᶠ N : ℕ in atTop,
      max (2 : ℝ) (Q₀ : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have h := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
        (max (2 : ℝ) (Q₀ : ℝ))
    filter_upwards [h] with N hN
    change max (2 : ℝ) (Q₀ : ℝ) ≤ Real.log (N : ℝ) at hN
    linarith
  filter_upwards [Erdos975PowerThreshold975.polylog_pow_eventually_le_nat R,
    hlogbig, eventually_ge_atTop (2 : ℕ)] with N hNpoly hlogbig hN
  intro q hq
  let B : ℝ := 1 + Real.log (N : ℝ)
  let Z : ℝ := B ^ j
  have hB2 : (2 : ℝ) ≤ B := le_trans (le_max_left _ _) hlogbig
  have hBpos : 0 < B := by linarith
  have hZpos : 0 < Z := by dsimp [Z]; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hBle : B ≤ B ^ R := by
    simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ B by linarith)
      (show 1 ≤ R by dsimp [R]; omega))
  have hQ₀q : Q₀ ≤ q := by
    have hh : (Q₀ : ℝ) ≤ (q : ℝ) :=
      (le_max_right (2 : ℝ) (Q₀ : ℝ)).trans (hlogbig.trans (hBle.trans hq))
    exact_mod_cast hh
  have hqposR : (0 : ℝ) < q := lt_of_lt_of_le (lt_of_lt_of_le hBpos hBle) hq
  have hqpos : 0 < q := by exact_mod_cast hqposR
  by_cases hqsize : q ≤ N ^ Erdos975PolynomialCutoff975.coefficientPower f
  · have hqD : q ≤ N ^ D := by
      calc
        q ≤ N ^ Erdos975PolynomialCutoff975.coefficientPower f := hqsize
        _ ≤ N ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
    have hqDreal : (q : ℝ) ≤ (N : ℝ) ^ D := by exact_mod_cast hqD
    have hρ : 0 ≤ polynomialRootCoeff f q :=
      Erdos975LocalCorrection.polynomialRootCoeff_nonneg f q
    have hρq : polynomialRootCoeff f q ≤ (q : ℝ) ^ ε := hQ₀ q hQ₀q
    have hρN : polynomialRootCoeff f q ≤ (N : ℝ) ^ ((D : ℝ) * ε) := by
      calc
        polynomialRootCoeff f q ≤ (q : ℝ) ^ ε := hρq
        _ ≤ ((N : ℝ) ^ D) ^ ε :=
          Real.rpow_le_rpow (Nat.cast_nonneg q) hqDreal hε.le
        _ = ((N : ℝ) ^ (D : ℝ)) ^ ε := by rw [Real.rpow_natCast]
        _ = (N : ℝ) ^ ((D : ℝ) * ε) :=
          (Real.rpow_mul (Nat.cast_nonneg N) _ _).symm
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
    have hρsq_q : (polynomialRootCoeff f q) ^ 2 ≤ (q : ℝ) := by
      calc
        _ ≤ ((q : ℝ) ^ ε) ^ 2 := pow_le_pow_left₀ hρ hρq 2
        _ = (q : ℝ) ^ (ε + ε) := by
          simpa only [pow_two] using (Real.rpow_add hqposR ε ε).symm
        _ ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 hεtwo
        _ = (q : ℝ) := Real.rpow_one _
    have hρsq_N : (polynomialRootCoeff f q) ^ 2 ≤ (N : ℝ) := by
      calc
        _ ≤ ((N : ℝ) ^ ((D : ℝ) * ε)) ^ 2 := pow_le_pow_left₀ hρ hρN 2
        _ = (N : ℝ) ^ ((D : ℝ) * ε + (D : ℝ) * ε) := by
          simpa only [pow_two] using (Real.rpow_add hNpos ((D : ℝ) * ε) ((D : ℝ) * ε)).symm
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hDεtwo
        _ = (N : ℝ) := Real.rpow_one _
    have hpow : Z ^ 2 = B ^ (2 * j) := by
      dsimp [Z]
      rw [← pow_mul]
      congr 1
      omega
    have hfour : 4 * Z ^ 2 ≤ B ^ R := by
      have hBsq : (4 : ℝ) ≤ B ^ 2 := by nlinarith
      have hh := mul_le_mul_of_nonneg_right hBsq (pow_nonneg hBpos.le (2 * j))
      rw [hpow]
      dsimp [R]
      have hindex : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [hindex, pow_add]
      nlinarith
    have hfourq : 4 * Z ^ 2 ≤ (q : ℝ) := hfour.trans hq
    have hfourN : 4 * Z ^ 2 ≤ (N : ℝ) := hfour.trans hNpoly
    have htwoρq : 2 * polynomialRootCoeff f q * Z ≤ (q : ℝ) := by
      nlinarith [sq_nonneg (polynomialRootCoeff f q - 2 * Z)]
    have htwoρN : 2 * polynomialRootCoeff f q * Z ≤ (N : ℝ) := by
      nlinarith [sq_nonneg (polynomialRootCoeff f q - 2 * Z)]
    have hhalfq : polynomialRootCoeff f q * Z / (q : ℝ) ≤ (1 : ℝ) / 2 := by
      apply (div_le_iff₀ hqposR).2
      linarith
    have hhalfN : polynomialRootCoeff f q * Z ≤ (N : ℝ) / 2 := by linarith
    have hNterm : (N : ℝ) * (polynomialRootCoeff f q * Z / (q : ℝ)) ≤
        (N : ℝ) / 2 := by
      have hh := mul_le_mul_of_nonneg_left hhalfq hNpos.le
      nlinarith
    have htotal : (polynomialRootCoeff f q * ((N : ℝ) / q + 1)) * Z ≤ N := by
      have heq : (polynomialRootCoeff f q * ((N : ℝ) / q + 1)) * Z =
          (N : ℝ) * (polynomialRootCoeff f q * Z / (q : ℝ)) +
            polynomialRootCoeff f q * Z := by ring
      rw [heq]
      linarith
    have hc : ((activeRootInputs f q N).card : ℝ) ≤
        polynomialRootCoeff f q * ((N : ℝ) / q + 1) := by
      calc
        _ ≤ ((rootInputs f q N).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (activeRootInputs_subset f q N)
        _ = rootCount f q N := rootInputs_card_eq_rootCount f q N
        _ ≤ _ := rootCount_le f q N hqpos
    apply (le_div_iff₀ hZpos).2
    exact (mul_le_mul_of_nonneg_right hc hZpos.le).trans htotal
  · rw [activeRootInputs_empty_of_modulus_large f N q hN (by omega)]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- Positive-weight inputs hit by at least one modulus in the finite family. -/
noncomputable def crtUnionInputs (f : ℤ[X]) (Q : Finset ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact Q.biUnion (fun q ↦ activeRootInputs f q N)

/-- The corresponding weighted union, with each input counted just once. -/
noncomputable def crtUnionMass (f : ℤ[X]) (Q : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ crtUnionInputs f Q N, (tau (value f n) : ℝ)

theorem crtUnionInputs_subset (f : ℤ[X]) (Q : Finset ℕ) (N : ℕ) :
    crtUnionInputs f Q N ⊆ Ioc 0 N := by
  classical
  apply Finset.biUnion_subset.mpr
  intro q hq
  exact (activeRootInputs_subset f q N).trans (Finset.filter_subset _ _)

/-- The active-input convention changes no divisor weight.  In particular,
negative and zero integer evaluations remain harmless even for growing
families of moduli. -/
theorem crtUnionMass_eq_raw (f : ℤ[X]) (Q : Finset ℕ) (N : ℕ) :
    crtUnionMass f Q N =
      ∑ n ∈ Q.biUnion (fun q ↦ rootInputs f q N), (tau (value f n) : ℝ) := by
  classical
  have hsub : crtUnionInputs f Q N ⊆ Q.biUnion (fun q ↦ rootInputs f q N) := by
    intro n hn
    obtain ⟨q, hq, hroot⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_biUnion.mpr ⟨q, hq, activeRootInputs_subset f q N hroot⟩
  unfold crtUnionMass
  apply Finset.sum_subset hsub
  intro n hn hnnot
  by_cases hv : value f n = 0
  · simp [hv, tau]
  · obtain ⟨q, hq, hroot⟩ := Finset.mem_biUnion.mp hn
    exfalso
    apply hnnot
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hroot, hv⟩⟩

/-- The union mass is exactly the specification's summand, restricted to the
positive inputs whose polynomial value satisfies at least one congruence. -/
theorem crtUnionMass_eq_spec_summands (f : ℤ[X]) (Q : Finset ℕ) (N : ℕ) :
    crtUnionMass f Q N =
      ∑ n ∈ (Ioc 0 N).filter (fun n : ℕ ↦ ∃ q ∈ Q, (q : ℤ) ∣ f.eval (n : ℤ)),
        (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
  classical
  rw [crtUnionMass_eq_raw]
  have hset : Q.biUnion (fun q ↦ rootInputs f q N) =
      (Ioc 0 N).filter (fun n : ℕ ↦ ∃ q ∈ Q, (q : ℤ) ∣ f.eval (n : ℤ)) := by
    ext n
    simp only [Finset.mem_biUnion, rootInputs, Finset.mem_filter, rootPredicate]
    constructor
    · rintro ⟨q, hq, hn, hd⟩
      exact ⟨hn, q, hq, hd⟩
    · rintro ⟨hn, q, hq, hd⟩
      exact ⟨q, hq, hn, hd⟩
  rw [hset]
  apply Finset.sum_congr rfl
  intro n hn
  simp [tau, value, Nat.floor_int, ArithmeticFunction.sigma_zero_apply]

/-- A polynomial-sized family of polynomially large CRT moduli cannot carry
main-scale divisor weight, provided its size exponent is strictly below
`min δ 1`.  The family may depend arbitrarily on `N` and the moduli may have
arbitrarily many prime factors.  This is an exceptional-set estimate, not
an assertion about the full normalized divisor sum. -/
theorem crtUnionMass_polylog_saving (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (δ β : ℝ) (hδ : 0 < δ) (hβ : β < min δ 1)
    (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ,
      (Q.card : ℝ) ≤ (N : ℝ) ^ β →
      (∀ q ∈ Q, (N : ℝ) ^ δ ≤ (q : ℝ)) →
      crtUnionMass f Q N ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  obtain ⟨A, hA, L, hdiscard⟩ :=
    Erdos975ExceptionalSets975.discard_sparse_irreducible_exceptional_set
      f hfdeg hirr (M + 1)
  let η : ℝ := (min δ 1 - β) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have htwoδ : β + η + η ≤ δ := by
    have h := min_le_left δ (1 : ℝ)
    dsimp [η]
    linarith
  have htwo1 : β + η + η ≤ 1 := by
    have h := min_le_right δ (1 : ℝ)
    dsimp [η]
    linarith
  have hlogbig : ∀ᶠ N : ℕ in atTop, A ≤ 1 + Real.log (N : ℝ) := by
    have h := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop A
    filter_upwards [h] with N hN
    change A ≤ Real.log (N : ℝ) at hN
    linarith
  filter_upwards [activeRootInputs_card_uniform f hfdeg hirr δ η hδ hη,
    two_polylog_le_rpow_eventually L η hη, hlogbig,
    eventually_ge_atTop (2 : ℕ)] with N hroots hpoly hlogbig hN
  intro Q hQsize hQlarge
  classical
  let B : ℝ := 1 + Real.log (N : ℝ)
  let Y : ℝ := B ^ L
  let Z : ℝ := (N : ℝ) ^ η
  let T : ℝ := (N : ℝ) ^ β
  let W : ℝ := (N : ℝ) ^ δ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hBpos : 0 < B := by dsimp [B]; linarith
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  have hZpos : 0 < Z := Real.rpow_pos_of_pos hNpos η
  have hTpos : 0 < T := Real.rpow_pos_of_pos hNpos β
  have hWpos : 0 < W := Real.rpow_pos_of_pos hNpos δ
  have hc : ((crtUnionInputs f Q N).card : ℝ) ≤
      ∑ q ∈ Q, ((activeRootInputs f q N).card : ℝ) := by
    have hh : (crtUnionInputs f Q N).card ≤
        ∑ q ∈ Q, (activeRootInputs f q N).card := Finset.card_biUnion_le
    exact_mod_cast hh
  have hsum : (∑ q ∈ Q, ((activeRootInputs f q N).card : ℝ)) ≤
      (Q.card : ℝ) * (Z * ((N : ℝ) / W + 1)) := by
    calc
      _ ≤ ∑ _q ∈ Q, Z * ((N : ℝ) / W + 1) := by
        apply Finset.sum_le_sum
        intro q hq
        exact hroots q (hQlarge q hq)
      _ = (Q.card : ℝ) * (Z * ((N : ℝ) / W + 1)) := by simp
  have hcard' : ((crtUnionInputs f Q N).card : ℝ) ≤
      T * (Z * ((N : ℝ) / W + 1)) := by
    calc
      _ ≤ (Q.card : ℝ) * (Z * ((N : ℝ) / W + 1)) := hc.trans hsum
      _ ≤ T * (Z * ((N : ℝ) / W + 1)) := by gcongr
  have hTZZ : T * Z * Z = (N : ℝ) ^ (β + η + η) := by
    dsimp [T, Z]
    rw [Real.rpow_add hNpos, Real.rpow_add hNpos]
  have hTZZW : T * Z * Z ≤ W := by
    rw [hTZZ]
    exact Real.rpow_le_rpow_of_exponent_le hN1 htwoδ
  have hTZZN : T * Z * Z ≤ (N : ℝ) := by
    rw [hTZZ]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hN1 htwo1)
  have htwo : 2 * T * Z * Y ≤ T * Z * Z := by
    change 2 * Y ≤ Z at hpoly
    have hh := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hTpos.le hZpos.le)
    nlinarith
  have hhalfW : T * Z * Y / W ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hWpos).2
    nlinarith [htwo.trans hTZZW]
  have hhalfN : T * Z * Y ≤ (N : ℝ) / 2 := by
    nlinarith [htwo.trans hTZZN]
  have hNterm : (N : ℝ) * (T * Z * Y / W) ≤ (N : ℝ) / 2 := by
    have hh := mul_le_mul_of_nonneg_left hhalfW hNpos.le
    nlinarith
  have htotal : (T * (Z * ((N : ℝ) / W + 1))) * Y ≤ N := by
    have heq : (T * (Z * ((N : ℝ) / W + 1))) * Y =
        (N : ℝ) * (T * Z * Y / W) + T * Z * Y := by ring
    rw [heq]
    linarith
  have hcard : ((crtUnionInputs f Q N).card : ℝ) ≤ (N : ℝ) / B ^ L := by
    apply (le_div_iff₀ (pow_pos hBpos L)).2
    change ((crtUnionInputs f Q N).card : ℝ) * Y ≤ (N : ℝ)
    exact (mul_le_mul_of_nonneg_right hcard' hYpos.le).trans htotal
  have hmass : crtUnionMass f Q N ≤ A * (N : ℝ) / B ^ (M + 1) :=
    hdiscard N hN (crtUnionInputs f Q N) (crtUnionInputs_subset f Q N) hcard
  have hAN : A * (N : ℝ) / B ≤ (N : ℝ) := by
    apply (div_le_iff₀ hBpos).2
    simpa only [B, mul_comm] using mul_le_mul_of_nonneg_right hlogbig hNpos.le
  calc
    crtUnionMass f Q N ≤ A * (N : ℝ) / B ^ (M + 1) := hmass
    _ = (A * (N : ℝ) / B) / B ^ M := by
      rw [pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (N : ℝ) / B ^ M := div_le_div_of_nonneg_right hAN (by positivity)

/-- A concrete instance: at most `N^(1/4)` moduli of size at least `N^(1/2)`
have negligible combined divisor mass, uniformly in the moduli. -/
theorem crtUnionMass_half_quarter (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ,
      (Q.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) →
      (∀ q ∈ Q, (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (q : ℝ)) →
      crtUnionMass f Q N ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  apply crtUnionMass_polylog_saving f hfdeg hirr ((1 : ℝ) / 2) ((1 : ℝ) / 4)
  · norm_num
  · norm_num

/-- Even a polylogarithmic number of moduli, each at least a sufficiently
large polylogarithmic power, carry at most `N` times any prescribed inverse
power of `1 + log N` in divisor weight.  The power needed for the modulus may
depend on `f`, `J`, and `M`, but the estimate is uniform in the moving family
`Q`. -/
theorem crtUnionMass_polylog_moduli (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (J M : ℕ) :
    ∃ R : ℕ, ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ,
      (Q.card : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ J →
      (∀ q ∈ Q, (1 + Real.log (N : ℝ)) ^ R ≤ (q : ℝ)) →
      crtUnionMass f Q N ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  obtain ⟨A, hA, L, hdiscard⟩ :=
    Erdos975ExceptionalSets975.discard_sparse_irreducible_exceptional_set
      f hfdeg hirr (M + 1)
  obtain ⟨R, hroots⟩ := activeRootInputs_card_polylog f hfdeg hirr (L + J)
  refine ⟨R, ?_⟩
  have hlogbig : ∀ᶠ N : ℕ in atTop, A ≤ 1 + Real.log (N : ℝ) := by
    have h := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop A
    filter_upwards [h] with N hN
    change A ≤ Real.log (N : ℝ) at hN
    linarith
  filter_upwards [hroots, hlogbig, eventually_ge_atTop (2 : ℕ)] with N hroots hlogbig hN
  intro Q hQsize hQlarge
  classical
  let B : ℝ := 1 + Real.log (N : ℝ)
  have hBpos : 0 < B := by dsimp [B]; linarith
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc : ((crtUnionInputs f Q N).card : ℝ) ≤
      ∑ q ∈ Q, ((activeRootInputs f q N).card : ℝ) := by
    have hh : (crtUnionInputs f Q N).card ≤
        ∑ q ∈ Q, (activeRootInputs f q N).card := Finset.card_biUnion_le
    exact_mod_cast hh
  have hsum : (∑ q ∈ Q, ((activeRootInputs f q N).card : ℝ)) ≤
      (Q.card : ℝ) * ((N : ℝ) / B ^ (L + J)) := by
    calc
      _ ≤ ∑ _q ∈ Q, (N : ℝ) / B ^ (L + J) := by
        apply Finset.sum_le_sum
        intro q hq
        exact hroots q (hQlarge q hq)
      _ = (Q.card : ℝ) * ((N : ℝ) / B ^ (L + J)) := by simp
  have hcard : ((crtUnionInputs f Q N).card : ℝ) ≤ (N : ℝ) / B ^ L := by
    calc
      _ ≤ (Q.card : ℝ) * ((N : ℝ) / B ^ (L + J)) := hc.trans hsum
      _ ≤ B ^ J * ((N : ℝ) / B ^ (L + J)) := by gcongr
      _ = (N : ℝ) / B ^ L := by
        rw [pow_add]
        field_simp
  have hmass : crtUnionMass f Q N ≤ A * (N : ℝ) / B ^ (M + 1) :=
    hdiscard N hN (crtUnionInputs f Q N) (crtUnionInputs_subset f Q N) hcard
  have hAN : A * (N : ℝ) / B ≤ (N : ℝ) := by
    apply (div_le_iff₀ hBpos).2
    simpa only [B, mul_comm] using mul_le_mul_of_nonneg_right hlogbig hNnonneg
  calc
    crtUnionMass f Q N ≤ A * (N : ℝ) / B ^ (M + 1) := hmass
    _ = (A * (N : ℝ) / B) / B ^ M := by
      rw [pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (N : ℝ) / B ^ M := div_le_div_of_nonneg_right hAN (by positivity)

/-- A primitive polynomial of degree `d` has no fixed prime divisor larger
than `d`.  No monicity or positivity assumption is used. -/
theorem fixed_prime_le_degree (f : ℤ[X]) (hprim : f.IsPrimitive)
    (p : ℕ) (hp : p.Prime)
    (hfixed : ∀ n : ℕ, (p : ℤ) ∣ f.eval (n : ℤ)) : p ≤ f.natDegree := by
  classical
  by_contra hnot
  have hdeg : f.natDegree < p := by omega
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let F : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have heval : ∀ r : ZMod p, F.eval r = 0 := by
    intro r
    have hroot := (Erdos975RootResidues.isRoot_natCast_iff_dvd f p r.val).2 (hfixed r.val)
    change F.eval (r.val : ZMod p) = 0 at hroot
    simpa only [ZMod.natCast_zmod_val] using hroot
  have hFdeg : F.natDegree < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact lt_of_le_of_lt Polynomial.natDegree_map_le hdeg
  have hFzero : F = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero F Function.injective_id heval hFdeg
  have hC : Polynomial.C (p : ℤ) ∣ f := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).2
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff i) p).mp
    have hc := congrArg (fun P : (ZMod p)[X] ↦ P.coeff i) hFzero
    simp only [F, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    change ((f.coeff i : ℤ) : ZMod p) = 0 at hc
    exact hc
  have hunit : IsUnit (p : ℤ) := hprim (p : ℤ) hC
  have hpone : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
  exact hp.ne_one hpone

/-- In particular, every fixed prime divisor of an admissible nonconstant
irreducible polynomial is at most its degree. -/
theorem fixed_prime_le_degree_of_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (p : ℕ) (hp : p.Prime)
    (hfixed : ∀ n : ℕ, (p : ℤ) ∣ f.eval (n : ℤ)) : p ≤ f.natDegree :=
  fixed_prime_le_degree f (hirr.isPrimitive hfdeg) p hp hfixed

/-- A prime dividing every sufficiently late value already divides every
value, by periodicity; hence it too cannot exceed the degree. -/
theorem eventually_fixed_prime_le_degree (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (p : ℕ) (hp : p.Prime)
    (hfixed : ∀ᶠ n : ℕ in atTop, (p : ℤ) ∣ f.eval (n : ℤ)) : p ≤ f.natDegree := by
  apply fixed_prime_le_degree_of_irreducible f hfdeg hirr p hp
  obtain ⟨T, hT⟩ := eventually_atTop.mp hfixed
  intro n
  have hp1 : 1 ≤ p := by have := hp.two_le; omega
  have hTp : T ≤ T * p := by simpa using Nat.mul_le_mul_left T hp1
  have hlarge : T ≤ n + T * p := by omega
  have hevent : rootPredicate f p (n + T * p) := hT _ hlarge
  exact Eq.mp ((rootPredicate_periodic f p).nat_mul T n) hevent

/- Two genuine higher-degree test polynomials. -/

/-- Reduction modulo a prime also proves irreducibility for a nonmonic
primitive polynomial, provided the leading coefficient survives reduction. -/
theorem irreducible_of_primitive_reduction
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {f : R[X]} (hf : f.IsPrimitive)
    (hlc : φ f.leadingCoeff ≠ 0) (hi : Irreducible (f.map φ)) : Irreducible f := by
  constructor
  · intro h
    exact hi.not_isUnit (h.map (Polynomial.mapRingHom φ))
  · intro a b hab
    have hmul : φ (a.leadingCoeff * b.leadingCoeff) ≠ 0 := by
      simpa [← Polynomial.leadingCoeff_mul, ← hab] using hlc
    have hla : φ a.leadingCoeff ≠ 0 := by
      intro hz
      apply hmul
      simp [map_mul, hz]
    have hlb : φ b.leadingCoeff ≠ 0 := by
      intro hz
      apply hmul
      simp [map_mul, hz]
    have hm : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
    rcases hi.isUnit_or_isUnit hm with ha | hb
    · left
      have hdeg : a.natDegree = 0 := by
        have h := Polynomial.natDegree_eq_zero_of_isUnit ha
        rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hla] at h
      have hc : Polynomial.C (a.coeff 0) ∣ f := by
        rw [← Polynomial.eq_C_of_natDegree_eq_zero hdeg, hab]
        exact dvd_mul_right a b
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      exact Polynomial.isUnit_C.mpr (hf (a.coeff 0) hc)
    · right
      have hdeg : b.natDegree = 0 := by
        have h := Polynomial.natDegree_eq_zero_of_isUnit hb
        rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hlb] at h
      have hc : Polynomial.C (b.coeff 0) ∣ f := by
        rw [← Polynomial.eq_C_of_natDegree_eq_zero hdeg, hab]
        exact dvd_mul_left b a
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      exact Polynomial.isUnit_C.mpr (hf (b.coeff 0) hc)

/-- This cubic is both nonmonic and has the fixed prime divisor `2`. -/
noncomputable def nonmonicFixedPrimeCubic : ℤ[X] :=
  C 2 * X ^ 3 + X ^ 2 + X + C 4

theorem nonmonicFixedPrimeCubic_degree : nonmonicFixedPrimeCubic.natDegree = 3 := by
  unfold nonmonicFixedPrimeCubic
  compute_degree!

theorem nonmonicFixedPrimeCubic_leading : nonmonicFixedPrimeCubic.leadingCoeff = 2 := by
  rw [Polynomial.leadingCoeff, nonmonicFixedPrimeCubic_degree]
  norm_num [nonmonicFixedPrimeCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]

theorem nonmonicFixedPrimeCubic_primitive : nonmonicFixedPrimeCubic.IsPrimitive := by
  intro a ha
  have hcoeff := (Polynomial.C_dvd_iff_dvd_coeff a nonmonicFixedPrimeCubic).mp ha 1
  have hc : nonmonicFixedPrimeCubic.coeff 1 = 1 := by
    norm_num [nonmonicFixedPrimeCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  rw [hc] at hcoeff
  exact isUnit_of_dvd_unit hcoeff isUnit_one

theorem nonmonicFixedPrimeCubic_irreducible : Irreducible nonmonicFixedPrimeCubic := by
  have hlc : (Int.castRingHom (ZMod 3)) nonmonicFixedPrimeCubic.leadingCoeff ≠ 0 := by
    rw [nonmonicFixedPrimeCubic_leading]
    decide
  apply irreducible_of_primitive_reduction (Int.castRingHom (ZMod 3))
    nonmonicFixedPrimeCubic_primitive hlc
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp only [Finset.mem_Icc]
    have hdeg := Polynomial.natDegree_map_of_leadingCoeff_ne_zero
      (Int.castRingHom (ZMod 3)) hlc
    rw [nonmonicFixedPrimeCubic_degree] at hdeg
    omega
  · intro r
    have h : 2 * r ^ 3 + r ^ 2 + r + 4 ≠ 0 := by fin_cases r <;> decide
    simpa [nonmonicFixedPrimeCubic, Polynomial.IsRoot] using h

theorem nonmonicFixedPrimeCubic_eventually_positive :
    ∀ᶠ z : ℤ in atTop, 1 ≤ nonmonicFixedPrimeCubic.eval z := by
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with z hz
  have hz3 : 0 ≤ z ^ 3 := pow_nonneg hz _
  simp only [nonmonicFixedPrimeCubic, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  nlinarith [sq_nonneg z]

theorem nonmonicFixedPrimeCubic_even (z : ℤ) :
    (2 : ℤ) ∣ nonmonicFixedPrimeCubic.eval z := by
  obtain ⟨w, hw⟩ := Int.two_dvd_mul_add_one z
  refine ⟨z ^ 3 + w + 2, ?_⟩
  simp only [nonmonicFixedPrimeCubic, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  nlinarith [hw]

/-- The cubic satisfies all hypotheses, has degree three and is genuinely
nonmonic, even though every one of its integer values is even. -/
theorem nonmonicFixedPrimeCubic_admissible :
    nonmonicFixedPrimeCubic.natDegree = 3 ∧ Irreducible nonmonicFixedPrimeCubic ∧
      (∀ᶠ z : ℤ in atTop, 1 ≤ nonmonicFixedPrimeCubic.eval z) ∧
      nonmonicFixedPrimeCubic.leadingCoeff = 2 ∧
      (∀ z : ℤ, (2 : ℤ) ∣ nonmonicFixedPrimeCubic.eval z) := by
  exact ⟨nonmonicFixedPrimeCubic_degree, nonmonicFixedPrimeCubic_irreducible,
    nonmonicFixedPrimeCubic_eventually_positive, nonmonicFixedPrimeCubic_leading,
    nonmonicFixedPrimeCubic_even⟩

/-- Both roots modulo `2` lift simply, despite the even leading coefficient. -/
theorem nonmonicFixedPrimeCubic_two_simple (r : ZMod 2) :
    ((nonmonicFixedPrimeCubic.derivative).map (Int.castRingHom (ZMod 2))).eval r ≠ 0 := by
  have h : (2 : ZMod 2) * (3 * r ^ 2) + 2 * r + 1 ≠ 0 := by
    fin_cases r <;> decide
  simpa [nonmonicFixedPrimeCubic, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat] using h

theorem nonmonicFixedPrimeCubic_rho_two_power (k : ℕ) (hk : 0 < k) :
    Erdos975RootResidues.congruenceRootCount nonmonicFixedPrimeCubic (2 ^ k) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hbase : Erdos975RootResidues.congruenceRootCount nonmonicFixedPrimeCubic 2 = 2 := by
    unfold Erdos975RootResidues.congruenceRootCount
    simp [nonmonicFixedPrimeCubic_even]
  have hcoef := Erdos975SimpleHensel.rootCoeff_prime_power_eq_prime_of_simple 2 k hk
    nonmonicFixedPrimeCubic (fun r _ ↦ nonmonicFixedPrimeCubic_two_simple r)
  have hcast : (Erdos975RootResidues.congruenceRootCount nonmonicFixedPrimeCubic (2 ^ k) : ℝ) = 2 := by
    rw [Erdos975RootResidues.congruenceRootCount_eq_rootCoeff, hcoef,
      ← Erdos975RootResidues.congruenceRootCount_eq_rootCoeff, hbase]
    norm_num
  exact_mod_cast hcast

/-- Exact periodic counting bounds for the fixed-prime cubic.  For every
fixed `k ≥ 1`, the inputs divisible by `2^k` have density `2 / 2^k`, with
an absolute counting error at most two. -/
theorem nonmonicFixedPrimeCubic_two_power_count_bounds (k N : ℕ) (hk : 0 < k) :
    2 * ((N : ℝ) / ((2 ^ k : ℕ) : ℝ) - 1) ≤
        rootCount nonmonicFixedPrimeCubic (2 ^ k) N ∧
      rootCount nonmonicFixedPrimeCubic (2 ^ k) N ≤
        2 * ((N : ℝ) / ((2 ^ k : ℕ) : ℝ) + 1) := by
  have h := Erdos975Periodic.count_error_bounds
    (rootPredicate nonmonicFixedPrimeCubic (2 ^ k)) (2 ^ k) N (by positivity)
    (rootPredicate_periodic nonmonicFixedPrimeCubic (2 ^ k))
  rw [root_period_card] at h
  have hrho : polynomialRootCoeff nonmonicFixedPrimeCubic (2 ^ k) = 2 := by
    rw [← Erdos975RootResidues.congruenceRootCount_eq_rootCoeff,
      nonmonicFixedPrimeCubic_rho_two_power k hk]
    norm_num
  simpa only [hrho, rootCount] using h

/-- The natural density of inputs divisible by `2^k` for the example is
exactly `2 / 2^k`.  It therefore decays geometrically as the fixed-prime
power grows.  This density statement is unweighted. -/
theorem nonmonicFixedPrimeCubic_two_power_density (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ ↦ rootCount nonmonicFixedPrimeCubic (2 ^ k) N / (N : ℝ))
      atTop (𝓝 ((2 : ℝ) / ((2 ^ k : ℕ) : ℝ))) := by
  let a : ℝ := ((2 ^ k : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hN : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hlo : Tendsto (fun N : ℕ ↦ (2 : ℝ) / a - 2 / (N : ℝ))
      atTop (𝓝 (2 / a)) := by simpa using herr.const_sub (2 / a)
  have hhi : Tendsto (fun N : ℕ ↦ (2 : ℝ) / a + 2 / (N : ℝ))
      atTop (𝓝 (2 / a)) := by simpa using herr.const_add (2 / a)
  change Tendsto _ _ (𝓝 (2 / a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hb := (nonmonicFixedPrimeCubic_two_power_count_bounds k N hk).1
    have hle := div_le_div_of_nonneg_right hb hNpos.le
    have heq : (2 : ℝ) / a - 2 / (N : ℝ) =
        (2 * ((N : ℝ) / a - 1)) / (N : ℝ) := by
      field_simp
    rw [heq]
    exact hle
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hb := (nonmonicFixedPrimeCubic_two_power_count_bounds k N hk).2
    have hle := div_le_div_of_nonneg_right hb hNpos.le
    have heq : (2 : ℝ) / a + 2 / (N : ℝ) =
        (2 * ((N : ℝ) / a + 1)) / (N : ℝ) := by
      field_simp
    rw [heq]
    exact hle

/-- The unrestricted-union CRT barrier applies to the nonmonic fixed-prime
cubic; the full limit of its divisor sum is not claimed. -/
theorem nonmonicFixedPrimeCubic_crt_barrier (δ β : ℝ) (hδ : 0 < δ)
    (hβ : β < min δ 1) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ,
      (Q.card : ℝ) ≤ (N : ℝ) ^ β →
      (∀ q ∈ Q, (N : ℝ) ^ δ ≤ (q : ℝ)) →
      crtUnionMass nonmonicFixedPrimeCubic Q N ≤
        (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  apply crtUnionMass_polylog_saving nonmonicFixedPrimeCubic
  · rw [nonmonicFixedPrimeCubic_degree]; decide
  · exact nonmonicFixedPrimeCubic_irreducible
  · exact hδ
  · exact hβ

/-- The fifth cyclotomic polynomial is an admissible quartic. -/
theorem cyclotomicFive_admissible :
    (cyclotomic 5 ℤ).natDegree = 4 ∧ Irreducible (cyclotomic 5 ℤ) ∧
      (∀ᶠ z : ℤ in atTop, 1 ≤ (cyclotomic 5 ℤ).eval z) := by
  have hdeg : (cyclotomic 5 ℤ).natDegree = 4 := by
    rw [natDegree_cyclotomic, Nat.totient_prime (by decide : Nat.Prime 5)]
  have hpoly : (cyclotomic 5 ℤ) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [cyclotomic_prime]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    ring
  refine ⟨hdeg, cyclotomic.irreducible (by decide), ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with z hz
  rw [hpoly]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  have h2 : 0 ≤ z ^ 2 := by positivity
  have h3 : 0 ≤ z ^ 3 := by positivity
  have h4 : 0 ≤ z ^ 4 := by positivity
  omega

theorem cyclotomicFive_crt_barrier (δ β : ℝ) (hδ : 0 < δ)
    (hβ : β < min δ 1) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ,
      (Q.card : ℝ) ≤ (N : ℝ) ^ β →
      (∀ q ∈ Q, (N : ℝ) ^ δ ≤ (q : ℝ)) →
      crtUnionMass (cyclotomic 5 ℤ) Q N ≤
        (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  apply crtUnionMass_polylog_saving (cyclotomic 5 ℤ)
  · rw [cyclotomicFive_admissible.1]; decide
  · exact cyclotomicFive_admissible.2.1
  · exact hδ
  · exact hβ

#print axioms irreducible_of_primitive_reduction
#print axioms fixed_prime_le_degree
#print axioms fixed_prime_le_degree_of_irreducible
#print axioms eventually_fixed_prime_le_degree
#print axioms crtUnionMass_half_quarter
#print axioms crtUnionMass_polylog_moduli
#print axioms activeRootInputs_card_polylog
#print axioms activeRootInputs_uniform_sqrt
#print axioms activeRootInputs_density_tendsto_zero
#print axioms nonmonicFixedPrimeCubic_admissible
#print axioms nonmonicFixedPrimeCubic_rho_two_power
#print axioms nonmonicFixedPrimeCubic_two_power_count_bounds
#print axioms nonmonicFixedPrimeCubic_two_power_density
#print axioms nonmonicFixedPrimeCubic_crt_barrier
#print axioms cyclotomicFive_admissible
#print axioms cyclotomicFive_crt_barrier
#print axioms crtUnionMass_eq_spec_summands
#print axioms crtUnionMass_eq_raw
#print axioms crtUnionMass_polylog_saving
#print axioms activeRootInputs_empty_of_modulus_large
#print axioms activeRootInputs_card_uniform
#print axioms congruenceMass_polylog_saving
#print axioms root_power_eventually_le_square
#print axioms root_eventually_le_rpow
#print axioms congruenceMass_sq_le
#print axioms congruenceMass_eq_zero_of_modulus_large
#print axioms two_polylog_le_rpow_eventually

end Erdos975CRTBarrier
