import Mathlib
import Submission.Spec

/-!
# Verified improvements to the partial work for Erdős Problem 5

This supporting file uses the exact definitions from `Submission.Spec`, but
neither admitted target declaration.  Its internal estimates are independently
proved, and it imports no part of the existing partial work.  In particular it
proves neither normalized-gap unboundedness nor that 0 is a limit point.

Its independently checked components are also available in
`Erdos5_Mertens.lean`, `IndependentLogNorm.lean`,
`Erdos5_NormalizedLower.lean`, and `Erdos5_NormalizedUpper.lean` under
`/workspace`.  The elementary Mertens portion is adapted from LeanPool's
`Erdos1196/PreliminariesMertens.lean`, whose original copyright notice is
retained below.  Internal namespaces here are renamed so that this bundle can
coexist with the independent modules.
-/

/-
Copyright (c) 2026 Math Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Inc
-/

/-
# Arithmetic preliminaries for primitive sets above `x`

This file collects the exact divisor identities, factorial decompositions, and bounded-error
Mertens estimate used later in the normalization and tail-sum arguments.

## Main statements

* `mertensEstimate`
-/

open scoped ArithmeticFunction BigOperators

namespace Erdos5BoundsMertens

/-- Partial sums of the von Mangoldt function divided by its index. -/
noncomputable def mertensPartialSum (t : ℕ) : ℝ :=
  (Finset.Icc 1 t).sum fun q => Λ q / (q : ℝ)

/-- The fractional-part correction in the standard factorial proof of Mertens' estimate. -/
private noncomputable def mertensFractionalError (t : ℕ) : ℝ :=
  (1 / t) * ∑ m ∈ Finset.Icc 1 t, Λ m * ((t : ℝ) / m - ((t / m : ℕ) : ℝ))

/--
On a positive index `m`, scaling the real quotient `(t : ℝ) / m` by `1 / t` recovers division by
`m`.
-/
private lemma one_div_mul_mul_natCast_div {a : ℝ} {t m : ℕ} (ht : t ≠ 0) :
    (1 / (t : ℝ)) * (a * ((t : ℝ) / m)) = a / (m : ℝ) := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  grind only

/-- The truncation error from replacing `t / m` by the integer quotient is `↑(t % m) / m`. -/
private lemma truncation_eq_mod_div {t m : ℕ} :
    ((t : ℝ) / m - ↑(t / m)) = ↑(t % m) / m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    apply (eq_div_iff hmR).2
    have hdecomp : (↑(t % m) : ℝ) + ↑(t / m) * m = t := by
      have h : (↑(t % m + m * (t / m)) : ℝ) = t := by exact_mod_cast (Nat.mod_add_div t m)
      simpa [Nat.cast_add, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h
    grind only

/-- The floor-truncation term in the Mertens decomposition is the fractional part of `t / m`. -/
private lemma truncation_eq_fract {t m : ℕ} :
    ((t : ℝ) / m - ↑(t / m)) = Int.fract ((t : ℝ) / m) := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod]
  exact truncation_eq_mod_div

/--
Rearranging the multiple count gives the factorial identity
`∑_{m ≤ N} Λ(m) * ⌊N / m⌋ = log (N!)`.
-/
private lemma sum_vonMangoldt_mul_div_eq_log_factorial (N : ℕ) :
    (Finset.Icc 1 N).sum (fun m => Λ m * ((N / m : ℕ) : ℝ)) =
      Real.log (Nat.factorial N) := by
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  have hprod : (∏ n ∈ Finset.Icc 1 N, (n : ℝ)) = Nat.factorial N := by
    rw [← Finset.Ico_add_one_right_eq_Icc 1 N, Finset.prod_Ico_eq_prod_range]
    simpa [Nat.succ_eq_add_one, add_comm] using
      show (∏ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ)) = Nat.factorial N from
        by exact_mod_cast Finset.prod_range_add_one_eq_factorial N
  calc
    (Finset.Icc 1 N).sum (fun m => Λ m * ((N / m : ℕ) : ℝ)) =
        ∑ n ∈ Finset.Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by rw [hI]
    _ = ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta) n := by
          simpa using
            (ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt N).symm
    _ = ∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ) := by
          simp [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log]
    _ = Real.log (Nat.factorial N) := by
          rw [← hI]
          rw [show (Finset.Icc 1 N).sum (fun n => Real.log (n : ℝ)) =
            Real.log (∏ n ∈ Finset.Icc 1 N, (n : ℝ)) from
            (Real.log_prod (fun n hn => Nat.cast_ne_zero.mpr
              (Nat.ne_of_gt (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hn).1)))).symm,
            hprod]

/-- Writing `N!` as a product of the integers `1, …, N` turns `log (N!)` into a sum of logs. -/
private lemma log_factorial_eq_sum_range (N : ℕ) :
    Real.log (Nat.factorial N) = ∑ i ∈ Finset.range N, Real.log ((i + 1 : ℕ) : ℝ) := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.log_prod]
  grind only

/-- The lower integral comparison `∫_1^N log t dt ≤ log N!`. -/
private lemma integral_log_le_log_factorial {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in ((1 : ℕ) : ℝ)..N, Real.log x ≤ Real.log (Nat.factorial N) := by
  have hmono : MonotoneOn Real.log (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) :=
    fun x hx y _ hxy => Real.log_le_log (lt_of_lt_of_le (by norm_num) hx.1) hxy
  calc
    ∫ x in ((1 : ℕ) : ℝ)..N, Real.log x
      ≤ ∑ i ∈ Finset.Ico 1 N, Real.log ((i + 1 : ℕ) : ℝ) :=
        MonotoneOn.integral_le_sum_Ico (f := Real.log) hN hmono
    _ = ∑ i ∈ Finset.range N, Real.log ((i + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range, ← Nat.sub_add_cancel hN, Finset.sum_range_succ']
        simp [Nat.cast_add, add_left_comm, add_comm]
    _ = Real.log (Nat.factorial N) := (log_factorial_eq_sum_range N).symm

/-- The upper integral comparison `log N! ≤ log N + ∫_1^N log t dt`. -/
private lemma log_factorial_le_log_add_integral_log {N : ℕ} (hN : 1 ≤ N) :
    Real.log (Nat.factorial N) ≤ Real.log N + ∫ x in ((1 : ℕ) : ℝ)..N, Real.log x := by
  have hmono : MonotoneOn Real.log (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) :=
    fun x hx y _ hxy => Real.log_le_log (lt_of_lt_of_le (by norm_num) hx.1) hxy
  have hsum : ∑ i ∈ Finset.Ico 1 N, Real.log (i : ℝ) ≤ ∫ x in ((1 : ℕ) : ℝ)..N, Real.log x :=
    MonotoneOn.sum_le_integral_Ico (f := Real.log) hN hmono
  have hsum' : ∑ i ∈ Finset.Ico 1 N, Real.log (i : ℝ) = Real.log (Nat.factorial (N - 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simpa [Nat.cast_add, add_comm] using (log_factorial_eq_sum_range (N - 1)).symm
  have hfac : Real.log (Nat.factorial N) = Real.log N + Real.log (Nat.factorial (N - 1)) := by
    rw [show Nat.factorial N = N * Nat.factorial (N - 1) from by
        simpa [Nat.succ_eq_add_one, Nat.sub_add_cancel hN] using Nat.factorial_succ (N - 1),
      Nat.cast_mul, Real.log_mul (by exact_mod_cast Nat.ne_of_gt hN)
        (by exact_mod_cast Nat.factorial_ne_zero (N - 1))]
  grind only

/-- Elementary two-sided bounds for `log N! / N`. -/
private lemma abs_log_factorial_div_sub_log_le_one {N : ℕ} (hN : 1 ≤ N) :
    |Real.log (Nat.factorial N) / N - Real.log N| ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hint : ∫ x in ((1 : ℕ) : ℝ)..N, Real.log x = (N : ℝ) * Real.log N - N + 1 := by
    simp [integral_log]
  have hlower : Real.log N - 1 ≤ Real.log (Nat.factorial N) / N := by
    apply (le_div_iff₀ hNpos).2
    linarith [show (N : ℝ) * Real.log N - N + 1 ≤ Real.log (Nat.factorial N) by
      simpa [hint] using integral_log_le_log_factorial hN]
  have hupper : Real.log (Nat.factorial N) / N ≤ Real.log N := by
    apply (div_le_iff₀ hNpos).2
    linarith [show Real.log (Nat.factorial N) ≤ Real.log N + ((N : ℝ) * Real.log N - N + 1) by
        simpa [hint] using log_factorial_le_log_add_integral_log hN,
      show Real.log N ≤ N - 1 by simpa using Real.log_le_sub_one_of_pos hNpos]
  grind only [= abs.eq_1, = max_def]

/-- The factorial decomposition of the Mertens partial sums. -/
private lemma mertensPartialSum_eq_log_factorial_div_add_fractional (t : ℕ) :
    mertensPartialSum t = Real.log (Nat.factorial t) / t + mertensFractionalError t := by
  by_cases ht : t = 0
  · subst ht
    simp [mertensPartialSum, mertensFractionalError]
  · rw [mertensPartialSum, mertensFractionalError]
    calc
      ∑ m ∈ Finset.Icc 1 t, Λ m / (m : ℝ) =
          ∑ m ∈ Finset.Icc 1 t,
            ((1 / (t : ℝ)) * (Λ m * (((t / m : ℕ) : ℝ))) +
              (1 / (t : ℝ)) * (Λ m * ((t : ℝ) / m - ↑(t / m)))) :=
            Finset.sum_congr rfl fun m _ => by
              rw [← one_div_mul_mul_natCast_div (a := Λ m) ht]
              ring
      _ = (1 / (t : ℝ)) * ∑ m ∈ Finset.Icc 1 t, Λ m * (((t / m : ℕ) : ℝ)) +
            (1 / (t : ℝ)) * ∑ m ∈ Finset.Icc 1 t, Λ m * ((t : ℝ) / m - ↑(t / m)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = Real.log (Nat.factorial t) / t + mertensFractionalError t := by
            rw [sum_vonMangoldt_mul_div_eq_log_factorial, mertensFractionalError]
            ring_nf

/-- The fractional correction term is nonnegative. -/
private lemma mertensFractionalError_nonneg {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ mertensFractionalError t := by
  rw [mertensFractionalError]
  exact mul_nonneg (one_div_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun m _ => by
      rw [truncation_eq_fract]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Int.fract_nonneg _))

/-- The fractional correction term is uniformly bounded by Chebyshev's estimate. -/
private lemma mertensFractionalError_le {t : ℕ} (ht : 2 ≤ t) :
    mertensFractionalError t ≤ Real.log 4 + 4 := by
  rw [mertensFractionalError]
  have hsum : ∑ m ∈ Finset.Icc 1 t, Λ m * ((t : ℝ) / m - ↑(t / m)) ≤
      ∑ m ∈ Finset.Icc 1 t, Λ m :=
    Finset.sum_le_sum fun m _ => by
      rw [truncation_eq_fract]
      have hfrac := (Int.fract_lt_one ((t : ℝ) / m)).le
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := m)]
  have hcheb : Chebyshev.psi t ≤ (Real.log 4 + 4) * t :=
    by simpa using Chebyshev.psi_le_const_mul_self (x := (t : ℝ)) (by positivity)
  have htR : 0 < (t : ℝ) := by positivity
  calc
    (1 / t : ℝ) * ∑ m ∈ Finset.Icc 1 t, Λ m * ((t : ℝ) / m - ↑(t / m))
      ≤ (1 / t : ℝ) * ∑ m ∈ Finset.Icc 1 t, Λ m :=
        mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr (le_of_lt htR))
    _ = Chebyshev.psi t / t := by
        simp [show Finset.Icc 1 t = Finset.Ioc 0 t from by ext n; simp; omega,
          Chebyshev.psi, Nat.floor_natCast, div_eq_mul_inv, mul_comm]
    _ ≤ Real.log 4 + 4 := (div_le_iff₀ htR).mpr hcheb

/-- Bounded-error form of Mertens' estimate:
`∑_{q ≤ t} Λ(q) / q = log t + O(1)` on the natural numbers. -/
lemma mertensEstimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃t : ℕ⦄, 2 ≤ t →
        |mertensPartialSum t - Real.log (t : ℝ)| ≤ C := by
  refine ⟨Real.log 4 + 5, by positivity, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := by omega
  rw [mertensPartialSum_eq_log_factorial_div_add_fractional t]
  calc
    |Real.log (Nat.factorial t) / t + mertensFractionalError t - Real.log (t : ℝ)|
      = |(Real.log (Nat.factorial t) / t - Real.log (t : ℝ)) + mertensFractionalError t| := by
          congr
          ring
    _ ≤ |Real.log (Nat.factorial t) / t - Real.log (t : ℝ)| + |mertensFractionalError t| :=
        abs_add_le _ _
    _ = |Real.log (Nat.factorial t) / t - Real.log (t : ℝ)| + mertensFractionalError t := by
        rw [abs_of_nonneg (mertensFractionalError_nonneg ht1)]
    _ ≤ 1 + (Real.log 4 + 4) := by
        gcongr
        · exact abs_log_factorial_div_sub_log_le_one ht1
        · exact mertensFractionalError_le ht
    _ = Real.log 4 + 5 := by ring


/-- A convenient lower estimate for the sum of logarithms. -/
lemma sum_log_range_lower {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n - Real.log n ≤
      ∑ i ∈ Finset.range n, Real.log (i : ℝ) := by
  have hint : (n : ℝ) * Real.log n - n + 1 ≤ Real.log (Nat.factorial n) := by
    simpa [integral_log] using integral_log_le_log_factorial hn
  have hsum : (∑ i ∈ Finset.range (n + 1), Real.log (i : ℝ)) =
      Real.log (Nat.factorial n) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, Real.log_zero]
    simpa using (log_factorial_eq_sum_range n).symm
  rw [Finset.sum_range_succ] at hsum
  linarith

end Erdos5BoundsMertens

#print axioms Erdos5BoundsMertens.mertensEstimate
#print axioms Erdos5BoundsMertens.sum_log_range_lower


/- Independent derivation of equivalence of logarithmic normalizations from Chebyshev. -/

open Filter Real Set
open scoped Topology Asymptotics

namespace Erdos5BoundsLogNorm

/-- A direct consequence of Chebyshev's lower bound, weaker than the PNT. -/
theorem pi_lower :
    ∀ᶠ x : ℝ in atTop,
      (Real.log 2 / 2) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 8 by positivity)
  filter_upwards [hs, eventually_ge_atTop (8 : ℝ)] with x hsmall hx
  have hxpos : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogx, abs_of_nonneg hxpos.le, id_eq] at hsmall
  have hx2 : x + 2 ≤ 2 * x := by linarith
  have hxlog : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    calc
      Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hx2
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (ne_of_gt hxpos)
  have hlog2x : Real.log 2 ≤ (Real.log 2 / 8) * x := by nlinarith
  have hlogtotal : Real.log (x + 2) ≤ (Real.log 2 / 4) * x := by linarith
  have hmain : (Real.log 2 / 2) * x ≤ (x - 1) * Real.log 2 - Real.log (x + 2) := by
    nlinarith
  have hden : 0 ≤ Real.log x := hlogx
  exact (div_le_div_of_nonneg_right hmain hden).trans (Chebyshev.pi_ge' (by linarith))

/-- Chebyshev already implies p_n ≤ n^(1+δ) eventually, for any positive δ. -/
theorem nth_prime_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < 1 + δ := by linarith
  have hcoef : 0 < Real.log 2 / (8 * (1 + δ)) := by positivity
  have hs := (isLittleO_log_rpow_atTop hδ).bound hcoef
  have hs' := (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).eventually hs
  have hpowT : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 + δ)) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  have hpi' := hpowT.eventually pi_lower
  filter_upwards [hs', hpi', eventually_ge_atTop 2] with n hsmall hpi hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hpowpos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hnpos δ
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogn.le, abs_of_nonneg hpowpos.le] at hsmall
  have hmul1 : (1 + δ) * Real.log n ≤ (Real.log 2 / 8) * (n : ℝ) ^ δ := by
    calc
      (1 + δ) * Real.log n ≤
          (1 + δ) * ((Real.log 2 / (8 * (1 + δ))) * (n : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left hsmall hd.le
      _ = (Real.log 2 / 8) * (n : ℝ) ^ δ := by field_simp
  have hlogpow : Real.log ((n : ℝ) ^ (1 + δ)) = (1 + δ) * Real.log n :=
    Real.log_rpow hnpos _
  have hpow : (n : ℝ) ^ (1 + δ) = (n : ℝ) * (n : ℝ) ^ δ := by
    rw [Real.rpow_add hnpos, Real.rpow_one]
  have hlargeprod : 0 < Real.log 2 * (n : ℝ) * (n : ℝ) ^ δ := by positivity
  have hcmp : (n : ℝ) * Real.log ((n : ℝ) ^ (1 + δ)) <
      (Real.log 2 / 2) * (n : ℝ) ^ (1 + δ) := by
    rw [hlogpow, hpow]
    have hp := mul_le_mul_of_nonneg_left hmul1 hnpos.le
    nlinarith
  have hden : 0 < Real.log ((n : ℝ) ^ (1 + δ)) := by
    rw [hlogpow]
    positivity
  have hless : (n : ℝ) < (Nat.primeCounting ⌊(n : ℝ) ^ (1 + δ)⌋₊ : ℝ) :=
    ((lt_div_iff₀ hden).2 hcmp).trans_le hpi
  have hnπ : n < Nat.primeCounting ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by exact_mod_cast hless
  have hncount : n < Nat.count Nat.Prime (⌊(n : ℝ) ^ (1 + δ)⌋₊ + 1) := hnπ
  have hnth : Nat.nth Nat.Prime n < ⌊(n : ℝ) ^ (1 + δ)⌋₊ + 1 :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).1 hncount
  have hnth_le : Nat.nth Nat.Prime n ≤ ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by omega
  exact (Nat.cast_le.mpr hnth_le).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))

/-- Only a Chebyshev lower bound is needed to compare log p_n and log n. -/
theorem log_prime_over_log_index :
    Tendsto (fun n : ℕ => Real.log (Nat.nth Nat.Prime n) / Real.log n) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlogn : 0 < Real.log n := Real.log_pos hn1
    have hpge : (n : ℝ) ≤ Nat.nth Nat.Prime n := by
      exact_mod_cast (show n ≤ Nat.nth Nat.Prime n by
        have ht := Nat.add_two_le_nth_prime n
        omega)
    have hlogp : Real.log n ≤ Real.log (Nat.nth Nat.Prime n) := Real.log_le_log hnpos hpge
    have hratio : (1 : ℝ) ≤ Real.log (Nat.nth Nat.Prime n) / Real.log n := by
      apply (le_div_iff₀ hlogn).2
      simpa using hlogp
    linarith
  · intro b hb
    let δ : ℝ := (b - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    filter_upwards [nth_prime_le_rpow δ hδ, eventually_ge_atTop 2] with n hp hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlogn : 0 < Real.log n := Real.log_pos hn1
    have hppos : (0 : ℝ) < Nat.nth Nat.Prime n := by exact_mod_cast (Nat.prime_nth_prime n).pos
    have hlogp : Real.log (Nat.nth Nat.Prime n) ≤ (1 + δ) * Real.log n := by
      calc
        Real.log (Nat.nth Nat.Prime n) ≤ Real.log ((n : ℝ) ^ (1 + δ)) :=
          Real.log_le_log hppos hp
        _ = (1 + δ) * Real.log n := Real.log_rpow hnpos _
    have hratio : Real.log (Nat.nth Nat.Prime n) / Real.log n ≤ 1 + δ := by
      apply (div_le_iff₀ hlogn).2
      simpa [mul_comm] using hlogp
    dsimp [δ] at hratio
    linarith

#print axioms log_prime_over_log_index

end Erdos5BoundsLogNorm


/-
# An elementary lower bound for the limsup of normalized prime gaps

This section assumes no prime-gap conjecture.
It uses an independently checked elementary Mertens estimate, the harmonic
number bound, and a telescoping argument.  It does **not** claim the
Westzynthius theorem that the normalized gaps are unbounded.
-/

open Filter Finset Real Set
open scoped Topology Asymptotics ArithmeticFunction

namespace Erdos5BoundsLower

noncomputable def normalizedGap (n : ℕ) : ℝ :=
  (primeGap n : ℝ) / Real.log (n : ℝ)

private lemma prime_weight_sum_le_mertens (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      Real.log (Nat.nth Nat.Prime i) / (Nat.nth Nat.Prime i : ℝ)) ≤
      Erdos5BoundsMertens.mertensPartialSum (Nat.nth Nat.Prime n) := by
  classical
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  have hsub : (Finset.range (n + 1)).image p ⊆ Finset.Icc 1 (p n) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_nth_prime i).one_le,
      Nat.nth_monotone Nat.infinite_setOfPred_prime hin⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ =>
    ArithmeticFunction.vonMangoldt q / (q : ℝ)) hsub
    (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
  have hinj : Set.InjOn p (↑(Finset.range (n + 1)) : Set ℕ) :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn
  have hrewrite :
      (∑ q ∈ (Finset.range (n + 1)).image p,
        ArithmeticFunction.vonMangoldt q / (q : ℝ)) =
      (∑ i ∈ Finset.range (n + 1),
        Real.log (p i) / (p i : ℝ)) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_nth_prime i)]
  rw [hrewrite] at hsum
  exact hsum

/-- A harmonic-tail lower bound when all primes in the tail lie below `a n log n`. -/
private lemma harmonic_tail_le_prime_weights (a : ℝ) (ha : 0 < a) (N n : ℕ)
    (hN : 2 ≤ N) (hNn : N ≤ n + 1)
    (hprime : ∀ i ≥ N, (Nat.nth Nat.Prime i : ℝ) ≤
      a * (i : ℝ) * Real.log (i : ℝ)) :
    ((harmonic (n + 1) : ℝ) - (harmonic N : ℝ)) / a ≤
      ∑ i ∈ Finset.range (n + 1),
        Real.log (Nat.nth Nat.Prime i) / (Nat.nth Nat.Prime i : ℝ) := by
  have hpoint : ∀ i ∈ Finset.Ico N (n + 1),
      (1 : ℝ) / (a * ((i + 1 : ℕ) : ℝ)) ≤
        Real.log (Nat.nth Nat.Prime i) / (Nat.nth Nat.Prime i : ℝ) := by
    intro i hi
    have hiN : N ≤ i := (Finset.mem_Ico.mp hi).1
    have hi2 : 2 ≤ i := hN.trans hiN
    have hiR : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hi1R : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
    have hpR : (0 : ℝ) < Nat.nth Nat.Prime i := by
      exact_mod_cast (Nat.prime_nth_prime i).pos
    have hilog : 0 ≤ Real.log i := (Real.log_pos hi1R).le
    have hpige : (i : ℝ) ≤ Nat.nth Nat.Prime i := by
      exact_mod_cast (show i ≤ Nat.nth Nat.Prime i by
        have := Nat.add_two_le_nth_prime i
        omega)
    have hlogle := Real.log_le_log hiR hpige
    have hplog : (Nat.nth Nat.Prime i : ℝ) ≤
        (a * ((i + 1 : ℕ) : ℝ)) * Real.log (Nat.nth Nat.Prime i) := by
      calc
        _ ≤ a * (i : ℝ) * Real.log i := hprime i hiN
        _ ≤ (a * ((i + 1 : ℕ) : ℝ)) * Real.log (Nat.nth Nat.Prime i) := by
          gcongr
          · exact_mod_cast (Nat.le_succ i)
    have hden : 0 < a * ((i + 1 : ℕ) : ℝ) := by positivity
    apply (div_le_div_iff₀ hden hpR).2
    simpa only [one_mul, mul_one, mul_comm] using hplog
  have htail : (∑ i ∈ Finset.Ico N (n + 1),
      ((i + 1 : ℕ) : ℝ)⁻¹) =
      (harmonic (n + 1) : ℝ) - (harmonic N : ℝ) := by
    rw [Finset.sum_Ico_eq_sub _ hNn]
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hscaled : (∑ i ∈ Finset.Ico N (n + 1),
      (1 : ℝ) / (a * ((i + 1 : ℕ) : ℝ))) =
      ((harmonic (n + 1) : ℝ) - (harmonic N : ℝ)) / a := by
    rw [← htail]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hsum := Finset.sum_le_sum hpoint
  rw [hscaled] at hsum
  refine hsum.trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  · intro i _ _
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)


/-- A consequence of Mertens: the nth prime is not eventually below
`a n log n` for any fixed `a < 1`.  This is a one-sided cofinal statement,
not the prime number theorem. -/
theorem not_eventually_prime_upper_below_one (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ¬ ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime n : ℝ) ≤ a * (n : ℝ) * Real.log (n : ℝ) := by
  intro hprime
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hprime
  let N : ℕ := max 2 N₀
  have hN : 2 ≤ N := le_max_left _ _
  have hprime' : ∀ i ≥ N, (Nat.nth Nat.Prime i : ℝ) ≤
      a * (i : ℝ) * Real.log (i : ℝ) := by
    intro i hi
    exact hN₀ i ((le_max_right _ _).trans hi)
  obtain ⟨C, hC, hmertens⟩ := Erdos5BoundsMertens.mertensEstimate
  let δ : ℝ := (1 - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlogT : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (Real.log (n : ℝ))‖ ≤ δ * ‖Real.log (n : ℝ)‖ :=
    hlogT.eventually (Real.isLittleO_log_id_atTop.bound hδ)
  have hbig : ∀ᶠ n : ℕ in atTop,
      a * C + (harmonic N : ℝ) < δ * Real.log (n : ℝ) :=
    (hlogT.const_mul_atTop hδ).eventually_gt_atTop _
  have hexists : ∀ᶠ n : ℕ in atTop,
      N ≤ n ∧ 3 ≤ n ∧
      ‖Real.log (Real.log (n : ℝ))‖ ≤ δ * ‖Real.log (n : ℝ)‖ ∧
      a * C + (harmonic N : ℝ) < δ * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 3, hsmall, hbig]
      with n hnN hn3 hs hb
    exact ⟨hnN, hn3, hs, hb⟩
  obtain ⟨n, hnN, hn3, hs, hb⟩ := hexists.exists
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hpR : (0 : ℝ) < Nat.nth Nat.Prime n := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have hp2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  have hpc : (Nat.nth Nat.Prime n : ℝ) ≤ (n : ℝ) * Real.log n := by
    have hh := hprime' n hnN
    have hc := mul_le_mul_of_nonneg_right ha1.le (mul_nonneg hnR.le hlogn.le)
    nlinarith
  have hlogp : Real.log (Nat.nth Nat.Prime n) ≤
      Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) := by
    calc
      _ ≤ Real.log ((n : ℝ) * Real.log n) := Real.log_le_log hpR hpc
      _ = _ := Real.log_mul hnR.ne' hlogn.ne'
  have hsmall' : Real.log (Real.log (n : ℝ)) ≤ δ * Real.log n := by
    have hh : |Real.log (Real.log (n : ℝ))| ≤ δ * Real.log n := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hlogn.le] using hs
    exact (le_abs_self _).trans hh
  have hH : Real.log (n : ℝ) ≤ (harmonic (n + 1) : ℝ) := by
    calc
      _ ≤ Real.log ((n + 1 + 1 : ℕ) : ℝ) := Real.log_le_log hnR (by exact_mod_cast (show n ≤ n + 1 + 1 by omega))
      _ ≤ (harmonic (n + 1) : ℝ) := log_add_one_le_harmonic (n + 1)
  have htail := harmonic_tail_le_prime_weights a ha N n hN (by omega) hprime'
  have hw := htail.trans (prime_weight_sum_le_mertens n)
  have hm : Erdos5BoundsMertens.mertensPartialSum (Nat.nth Nat.Prime n) ≤
      Real.log (Nat.nth Nat.Prime n) + C := by
    have hh := (abs_le.mp (hmertens hp2)).2
    linarith
  have hmain : (harmonic (n + 1) : ℝ) - (harmonic N : ℝ) ≤
      (Real.log (Nat.nth Nat.Prime n) + C) * a :=
    (div_le_iff₀ ha).1 (hw.trans hm)
  have hδlog : 0 ≤ δ * Real.log n := mul_nonneg hδ.le hlogn.le
  have hcoeff : a * (δ * Real.log n) ≤ δ * Real.log n := by nlinarith
  have hsmallprod : a * Real.log (Real.log (n : ℝ)) ≤ a * (δ * Real.log n) :=
    mul_le_mul_of_nonneg_left hsmall' ha.le
  dsimp [δ] at *
  nlinarith


private lemma gap_cast (n : ℕ) :
    (primeGap n : ℝ) = (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n := by
  dsimp [primeGap]
  rw [Nat.cast_sub (le_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)))]

/-- Eventual bounds for normalized gaps telescope into any slightly larger
`p_n / (n log n)` bound. -/
theorem eventual_prime_upper_of_gap_upper (B a : ℝ) (hB : 0 ≤ B) (hBa : B < a)
    (hgap : ∀ᶠ n : ℕ in atTop, normalizedGap n ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime n : ℝ) ≤ a * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hgap
  let N : ℕ := max 2 N₀
  have hN : 2 ≤ N := le_max_left _ _
  have hgap' : ∀ i ≥ N, normalizedGap i ≤ B := by
    intro i hi
    exact hN₀ i ((le_max_right _ _).trans hi)
  have hd : 0 < a - B := sub_pos.mpr hBa
  have hlarge : ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime N : ℝ) ≤ (a - B) * (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 3, hlarge] with n hnN hn3 hlarge
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlogone : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnR]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hn3)
  have hpoint : ∀ i ∈ Finset.Ico N n, (primeGap i : ℝ) ≤ B * Real.log (n : ℝ) := by
    intro i hi
    have hiN := (Finset.mem_Ico.mp hi).1
    have hin := (Finset.mem_Ico.mp hi).2
    have hi2 : 2 ≤ i := hN.trans hiN
    have hiR : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hi1 : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
    have hilog : 0 < Real.log (i : ℝ) := Real.log_pos hi1
    have hmul : (primeGap i : ℝ) ≤ B * Real.log (i : ℝ) := by
      apply (div_le_iff₀ hilog).1
      exact hgap' i hiN
    have hlogle : Real.log (i : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hiR (by exact_mod_cast (Nat.le_of_lt hin))
    exact hmul.trans (mul_le_mul_of_nonneg_left hlogle hB)
  have hsum : (∑ i ∈ Finset.Ico N n, (primeGap i : ℝ)) ≤
      ((n - N : ℕ) : ℝ) * (B * Real.log n) := by
    calc
      _ ≤ ∑ _i ∈ Finset.Ico N n, B * Real.log n := Finset.sum_le_sum hpoint
      _ = _ := by simp [nsmul_eq_mul]
  have htel : (∑ i ∈ Finset.Ico N n, (primeGap i : ℝ)) =
      (Nat.nth Nat.Prime n : ℝ) - Nat.nth Nat.Prime N := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [gap_cast]
    simpa only [Nat.add_assoc, Nat.add_sub_of_le hnN, Nat.add_zero] using
      (Finset.sum_range_sub (fun i : ℕ => (Nat.nth Nat.Prime (N + i) : ℝ)) (n - N))
  have hsum' : (Nat.nth Nat.Prime n : ℝ) - Nat.nth Nat.Prime N ≤
      (n : ℝ) * (B * Real.log n) := by
    have hsubR : ((n - N : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n N)
    have hh := mul_le_mul_of_nonneg_right hsubR (mul_nonneg hB hlogn.le)
    rw [htel] at hsum
    exact hsum.trans hh
  have hstart : (Nat.nth Nat.Prime N : ℝ) ≤ (a - B) * (n : ℝ) * Real.log n := by
    have hbase : 0 ≤ (a - B) * (n : ℝ) := mul_nonneg hd.le hnR.le
    have hh : (a - B) * (n : ℝ) ≤ (a - B) * (n : ℝ) * Real.log n := by
      nlinarith [mul_nonneg hbase (sub_nonneg.mpr hlogone)]
    exact hlarge.trans hh
  nlinarith

/-- For every `B < 1`, gaps exceeding `B log n` occur arbitrarily late.
Equivalently, the limsup of the normalized gaps is at least one. -/
theorem normalizedGap_frequently_gt (B : ℝ) (hB : B < 1) :
    ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n := by
  intro N
  by_cases hB0 : 0 ≤ B
  · by_contra h
    push Not at h
    let a : ℝ := (B + 1) / 2
    have ha : 0 < a := by dsimp [a]; linarith
    have ha1 : a < 1 := by dsimp [a]; linarith
    have hBa : B < a := by dsimp [a]; linarith
    have hevent : ∀ᶠ n : ℕ in atTop, normalizedGap n ≤ B :=
      Filter.eventually_atTop.2 ⟨N, h⟩
    exact not_eventually_prime_upper_below_one a ha ha1
      (eventual_prime_upper_of_gap_upper B a hB0 hBa hevent)
  · refine ⟨N, le_rfl, ?_⟩
    have hnonneg : 0 ≤ normalizedGap N :=
      div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    linarith


/-- If the normalized gaps are eventually bounded above, they have a finite
subsequential limit at least `1`. -/
theorem finite_large_cluster_of_eventually_bounded (M : ℝ)
    (hbound : ∀ᶠ n : ℕ in atTop, normalizedGap n ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ C ≤ M ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) := by
  let S : Set ℝ := {c | MapClusterPt c atTop normalizedGap}
  have hclosed : IsClosed S := isClosed_setOfPred_clusterPt
  have hbdd : BddAbove S := by
    refine ⟨M, ?_⟩
    intro c hc
    exact isClosed_Iic.mem_of_mapClusterPt hc hbound
  have hcluster (b : ℝ) (hb : b < 1) : ∃ c ∈ S, b ≤ c := by
    have hf : ∃ᶠ n : ℕ in atTop, normalizedGap n ∈ Set.Icc b M := by
      rw [Filter.frequently_atTop]
      intro k
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hbound
      obtain ⟨n, hn, hbig⟩ := normalizedGap_frequently_gt b hb (max N k)
      exact ⟨n, (le_max_right _ _).trans hn, hbig.le,
        hN n ((le_max_left _ _).trans hn)⟩
    obtain ⟨c, hc, φ, hφ, hlim⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc b M)).tendsto_subseq' hf
    have hcS : c ∈ S := hlim.mapClusterPt.of_comp hφ.tendsto_atTop
    exact ⟨c, hcS, hc.1⟩
  have hne : S.Nonempty := by
    obtain ⟨c, hc, _⟩ := hcluster 0 (by norm_num)
    exact ⟨c, hc⟩
  have hsup : sSup S ∈ S := hclosed.csSup_mem hne hbdd
  have hsup_ge : 1 ≤ sSup S := by
    by_contra h
    have hlt : sSup S < 1 := lt_of_not_ge h
    let b := (sSup S + 1) / 2
    have hb : b < 1 := by dsimp [b]; linarith
    obtain ⟨c, hc, hbc⟩ := hcluster b hb
    have hcSup : c ≤ sSup S := le_csSup hbdd hc
    dsimp [b] at hbc
    linarith
  have hsup_le : sSup S ≤ M := isClosed_Iic.mem_of_mapClusterPt hsup hbound
  obtain ⟨n, hn, hlim⟩ := MapClusterPt.tendsto_subseq hsup
  exact ⟨sSup S, hsup_ge, hsup_le, n, hn, by simpa only [Function.comp_def] using hlim⟩

/-- If there is no finite cluster at least 1, Westzynthius' cofinal
unboundedness statement follows.  This is a conditional reduction, not a
proof that the hypothesis holds. -/
theorem no_large_finite_cluster_forces_unbounded
    (hno : ∀ C : ℝ, 1 ≤ C → ¬ MapClusterPt C atTop normalizedGap) :
    ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n := by
  intro B N
  by_contra h
  have ht : ∀ n ≥ N, normalizedGap n ≤ B := by simpa only [not_exists, not_and, not_lt] using h
  have hb : ∀ᶠ n : ℕ in atTop, normalizedGap n ≤ B := Filter.eventually_atTop.2 ⟨N, ht⟩
  obtain ⟨C, hC, _, n, hn, hlim⟩ := finite_large_cluster_of_eventually_bounded B hb
  have hcluster : MapClusterPt C atTop normalizedGap :=
    (show Tendsto (normalizedGap ∘ n) atTop (𝓝 C) from hlim).mapClusterPt.of_comp hn.tendsto_atTop
  exact hno C hC hcluster

/-- Either the normalized gaps are unbounded, or they possess a finite
cluster point at least `1`. -/
theorem unbounded_or_finite_cluster_ge_one :
    (∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n) ∨
      (∃ C : ℝ, 1 ≤ C ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)) := by
  by_cases h : ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨B, N, hbound⟩ := h
    obtain ⟨C, hC, _, n, hn, hlim⟩ := finite_large_cluster_of_eventually_bounded B
      (Filter.eventually_atTop.2 ⟨N, hbound⟩)
    exact ⟨C, hC, n, hn, hlim⟩

#print axioms unbounded_or_finite_cluster_ge_one
#print axioms no_large_finite_cluster_forces_unbounded
#print axioms finite_large_cluster_of_eventually_bounded
#print axioms normalizedGap_frequently_gt
#print axioms eventual_prime_upper_of_gap_upper
#print axioms not_eventually_prime_upper_below_one
#print axioms prime_weight_sum_le_mertens
#print axioms harmonic_tail_le_prime_weights

end Erdos5BoundsLower


/-
# An elementary upper bound on the liminf of normalized prime gaps

This section assumes no prime-gap conjecture.
The checked Mertens estimate, the summability of the prime-power correction,
and a Chebyshev logarithm comparison yield a finite cluster in `[0,1]`.
-/

open Filter Finset Real Set
open scoped Topology Asymptotics ArithmeticFunction

namespace Erdos5BoundsUpper

open Erdos5BoundsLower

/-- Contributions of higher prime powers to the first Mertens sum are summable. -/
private lemma nonprime_weight_summable :
    Summable (fun n : ℕ => (if n.Prime then 0 else Λ n) / (n : ℝ)) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  have hh (n : ℕ) : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
    have hc : (n : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [ArithmeticFunction.vonMangoldt.residueClass, hc]
  simpa only [hh] using h

private lemma prime_image_eq (n : ℕ) :
    (Finset.range (n + 1)).image (Nat.nth Nat.Prime) =
      (Finset.Icc 1 (Nat.nth Nat.Prime n)).filter Nat.Prime := by
  classical
  ext q
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨(Nat.prime_nth_prime i).one_le,
      Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)⟩,
      Nat.prime_nth_prime i⟩
  · rintro ⟨⟨hq1, hqn⟩, hq⟩
    let i := Nat.count Nat.Prime q
    have hi : Nat.nth Nat.Prime i = q := Nat.nth_count hq
    have hin : i ≤ n := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp (by simpa [hi] using hqn)
    exact ⟨i, by omega, hi⟩

/-- The Mertens sum differs from the sum of prime terms by at most one fixed constant. -/
private lemma mertens_le_prime_weights_add_constant (n : ℕ) :
    Erdos5BoundsMertens.mertensPartialSum (Nat.nth Nat.Prime n) ≤
      (∑ i ∈ Finset.range (n + 1),
        Real.log (Nat.nth Nat.Prime i) / (Nat.nth Nat.Prime i : ℝ)) +
      ∑' q : ℕ, (if q.Prime then 0 else Λ q) / (q : ℝ) := by
  classical
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  let T : Finset ℕ := Finset.Icc 1 (p n)
  let nonpr : ℕ → ℝ := fun q => (if q.Prime then 0 else Λ q) / (q : ℝ)
  have hnonn : ∀ q : ℕ, 0 ≤ nonpr q := by
    intro q
    dsimp [nonpr]
    split_ifs
    · simp
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hsum : (∑ q ∈ T, nonpr q) ≤ ∑' q, nonpr q :=
    Summable.sum_le_tsum T (fun q _ => hnonn q) nonprime_weight_summable
  have hprime : (∑ q ∈ T, (if q.Prime then Λ q / (q : ℝ) else 0)) =
      (∑ i ∈ Finset.range (n + 1), Real.log (p i) / (p i : ℝ)) := by
    rw [← Finset.sum_filter]
    rw [← prime_image_eq n]
    rw [Finset.sum_image ((Nat.nth_injective Nat.infinite_setOfPred_prime).injOn)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_nth_prime i)]
  have hsplit : Erdos5BoundsMertens.mertensPartialSum (p n) =
      (∑ q ∈ T, (if q.Prime then Λ q / (q : ℝ) else 0)) +
        ∑ q ∈ T, nonpr q := by
    dsimp only [Erdos5BoundsMertens.mertensPartialSum, T, p, nonpr]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    split_ifs <;> simp
  rw [hsplit, hprime]
  exact add_le_add le_rfl hsum


/-- Mertens' estimate also rules out an eventual lower bound `a n log n`
with fixed `a > 1`.  Again this is only a cofinal, one-sided statement. -/
theorem not_eventually_prime_lower_above_one (a : ℝ) (ha : 1 < a) :
    ¬ ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) * Real.log (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
  intro hprime
  let c : ℝ := (a + 1) / 2
  have hc : 1 < c := by dsimp [c]; linarith
  have hca : c < a := by dsimp [c]; linarith
  have ha0 : 0 < a := by linarith
  let k : ℝ := c / a
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hk1 : k < 1 := by dsimp [k]; exact (div_lt_one₀ ha0).2 hca
  have hratio : ∀ᶠ i : ℕ in atTop,
      Real.log (Nat.nth Nat.Prime i) / Real.log (i : ℝ) ≤ c :=
    Erdos5BoundsLogNorm.log_prime_over_log_index.eventually_le_const hc
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hprime.and hratio)
  let N : ℕ := max 2 N₀
  have hN : 2 ≤ N := le_max_left _ _
  have htail : ∀ i ≥ N,
      a * (i : ℝ) * Real.log (i : ℝ) ≤ (Nat.nth Nat.Prime i : ℝ) ∧
      Real.log (Nat.nth Nat.Prime i) / Real.log (i : ℝ) ≤ c := by
    intro i hi
    exact hN₀ i ((le_max_right _ _).trans hi)
  obtain ⟨C, hC, hmertens⟩ := Erdos5BoundsMertens.mertensEstimate
  let K : ℝ := ∑ i ∈ Finset.range N,
    Real.log (Nat.nth Nat.Prime i) / (Nat.nth Nat.Prime i : ℝ)
  let R : ℝ := ∑' q : ℕ, (if q.Prime then 0 else Λ q) / (q : ℝ)
  have hlogT : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ n : ℕ in atTop,
      K + R + C + k < (1 - k) * Real.log (n : ℝ) :=
    (hlogT.const_mul_atTop (sub_pos.mpr hk1)).eventually_gt_atTop _
  have he : ∀ᶠ n : ℕ in atTop,
      N ≤ n ∧ 2 ≤ n ∧ K + R + C + k < (1 - k) * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2, hbig] with n hn h2 hb
    exact ⟨hn, h2, hb⟩
  obtain ⟨n, hnN, hn2, hbig⟩ := he.exists
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < Nat.nth Nat.Prime n := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have hp2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log (Nat.nth Nat.Prime n) := by
    apply Real.log_le_log hnR
    exact_mod_cast (show n ≤ Nat.nth Nat.Prime n by
      have := Nat.add_two_le_nth_prime n
      omega)
  have hpoint : ∀ i ∈ Finset.Ico N (n + 1),
      Real.log (Nat.nth Nat.Prime i) / (Nat.nth Nat.Prime i : ℝ) ≤ k / (i : ℝ) := by
    intro i hi
    have hiN := (Finset.mem_Ico.mp hi).1
    have hi2 : 2 ≤ i := hN.trans hiN
    have hiR : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hi1 : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
    have hiLog : 0 < Real.log (i : ℝ) := Real.log_pos hi1
    have hpR' : (0 : ℝ) < Nat.nth Nat.Prime i := by
      exact_mod_cast (Nat.prime_nth_prime i).pos
    obtain ⟨hlo, hrat⟩ := htail i hiN
    have hup : Real.log (Nat.nth Nat.Prime i) ≤ c * Real.log i := by
      exact (div_le_iff₀ hiLog).1 hrat
    have hprod1 := mul_le_mul_of_nonneg_right hup hiR.le
    have hprod2 := mul_le_mul_of_nonneg_left hlo hk0
    have hid : k * (a * (i : ℝ) * Real.log i) = (c * Real.log i) * (i : ℝ) := by
      dsimp [k]
      field_simp
    rw [hid] at hprod2
    apply (div_le_div_iff₀ hpR' hiR).2
    linarith
  have hharm : (∑ i ∈ Finset.Ico N (n + 1), (i : ℝ)⁻¹) ≤ (harmonic n : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_Ico] at hi
          simp only [Finset.mem_Icc]
          omega
        · intro i _ _
          positivity
      _ = (harmonic n : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hS : (∑ i ∈ Finset.range (n + 1),
      Real.log (Nat.nth Nat.Prime i) / (Nat.nth Nat.Prime i : ℝ)) ≤
      K + k * (harmonic n : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show N ≤ n + 1 by omega)]
    change K + (∑ i ∈ Finset.Ico N (n + 1),
      Real.log (Nat.nth Nat.Prime i) / (Nat.nth Nat.Prime i : ℝ)) ≤ _
    have hh := Finset.sum_le_sum hpoint
    have heq : (∑ i ∈ Finset.Ico N (n + 1), k / (i : ℝ)) =
        k * ∑ i ∈ Finset.Ico N (n + 1), (i : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [div_eq_mul_inv]
    rw [heq] at hh
    have hh' := mul_le_mul_of_nonneg_left hharm hk0
    linarith
  have hM := mertens_le_prime_weights_add_constant n
  have hm : Real.log (Nat.nth Nat.Prime n) - C ≤
      Erdos5BoundsMertens.mertensPartialSum (Nat.nth Nat.Prime n) := by
    have hh := (abs_le.mp (hmertens hp2)).1
    linarith
  have hharm' : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
  have hupper : k * (harmonic n : ℝ) ≤ k * (1 + Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hharm' hk0
  change Erdos5BoundsMertens.mertensPartialSum (Nat.nth Nat.Prime n) ≤ _ + R at hM
  nlinarith


private lemma gap_cast (n : ℕ) :
    (primeGap n : ℝ) = (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n := by
  dsimp [primeGap]
  rw [Nat.cast_sub (le_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)))]

/-- Eventual lower bounds on normalized gaps telescope into any slightly
smaller lower bound for `p_n / (n log n)`. -/
theorem eventual_prime_lower_of_gap_lower (B a : ℝ) (hB : 0 < B) (hBa : a < B)
    (hgap : ∀ᶠ n : ℕ in atTop, B ≤ normalizedGap n) :
    ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) * Real.log (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hgap
  let N : ℕ := max 2 N₀
  have hN : 2 ≤ N := le_max_left _ _
  have hgap' : ∀ i ≥ N, B ≤ normalizedGap i := by
    intro i hi
    exact hN₀ i ((le_max_right _ _).trans hi)
  let L : ℝ := ∑ i ∈ Finset.range N, Real.log (i : ℝ)
  have hnatT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogT : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnatT
  have hprodT : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
    hnatT.atTop_mul_atTop₀ hlogT
  have hratioT : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ) + 1 / (n : ℝ) +
      L / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) := by
    simpa using ((hlogT.const_div_atTop 1).add (hnatT.const_div_atTop 1)).add
      (hprodT.const_div_atTop L)
  have heps : 0 < (B - a) / B := div_pos (sub_pos.mpr hBa) hB
  have hsmall : ∀ᶠ n : ℕ in atTop,
      1 / Real.log (n : ℝ) + 1 / (n : ℝ) + L / ((n : ℝ) * Real.log (n : ℝ)) <
        (B - a) / B := hratioT.eventually_lt_const heps
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2, hsmall] with n hnN hn2 hs
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have heq : ((n : ℝ) + Real.log n + L) / ((n : ℝ) * Real.log n) =
      1 / Real.log n + 1 / (n : ℝ) + L / ((n : ℝ) * Real.log n) := by
    field_simp
  rw [← heq] at hs
  have hrem : ((n : ℝ) + Real.log n + L) * B <
      (B - a) * ((n : ℝ) * Real.log n) :=
    (div_lt_div_iff₀ (mul_pos hnR hlogn) hB).1 hs
  have hpoint : ∀ i ∈ Finset.Ico N n, B * Real.log (i : ℝ) ≤ (primeGap i : ℝ) := by
    intro i hi
    have hiN := (Finset.mem_Ico.mp hi).1
    have hi2 : 2 ≤ i := hN.trans hiN
    have hi1 : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
    have hiLog : 0 < Real.log (i : ℝ) := Real.log_pos hi1
    exact (le_div_iff₀ hiLog).1 (hgap' i hiN)
  have hsum : B * (∑ i ∈ Finset.Ico N n, Real.log (i : ℝ)) ≤
      ∑ i ∈ Finset.Ico N n, (primeGap i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have htel : (∑ i ∈ Finset.Ico N n, (primeGap i : ℝ)) =
      (Nat.nth Nat.Prime n : ℝ) - Nat.nth Nat.Prime N := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [gap_cast]
    simpa only [Nat.add_assoc, Nat.add_sub_of_le hnN, Nat.add_zero] using
      (Finset.sum_range_sub (fun i : ℕ => (Nat.nth Nat.Prime (N + i) : ℝ)) (n - N))
  have hlogsum : (n : ℝ) * Real.log n - n - Real.log n - L ≤
      ∑ i ∈ Finset.Ico N n, Real.log (i : ℝ) := by
    rw [Finset.sum_Ico_eq_sub _ hnN]
    dsimp [L]
    linarith [Erdos5BoundsMertens.sum_log_range_lower (n := n) (by omega)]
  have hproduct := mul_le_mul_of_nonneg_left hlogsum hB.le
  have hpN : (0 : ℝ) ≤ Nat.nth Nat.Prime N := Nat.cast_nonneg _
  rw [htel] at hsum
  nlinarith

/-- For every `B > 1`, normalized gaps below `B` occur arbitrarily late.
Equivalently, their liminf is at most 1. -/
theorem normalizedGap_frequently_lt (B : ℝ) (hB : 1 < B) :
    ∀ N : ℕ, ∃ n ≥ N, normalizedGap n < B := by
  intro N
  by_contra h
  push Not at h
  let a : ℝ := (B + 1) / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have haB : a < B := by dsimp [a]; linarith
  have hB0 : 0 < B := by linarith
  have hevent : ∀ᶠ n : ℕ in atTop, B ≤ normalizedGap n :=
    Filter.eventually_atTop.2 ⟨N, h⟩
  exact not_eventually_prime_lower_above_one a ha
    (eventual_prime_lower_of_gap_lower B a hB0 haB hevent)


/-- An actual finite normalized prime-gap cluster lies in the sharper
interval `[0,1]`.  The point is not explicitly identified. -/
theorem exists_cluster_in_unit_interval :
    ∃ C : ℝ, C ∈ Set.Icc 0 1 ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) := by
  let S : Set ℝ := {c | MapClusterPt c atTop normalizedGap}
  have hclosed : IsClosed S := isClosed_setOfPred_clusterPt
  have hnonneg (i : ℕ) : 0 ≤ normalizedGap i :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    intro c hc
    exact isClosed_Ici.mem_of_mapClusterPt hc (Filter.Eventually.of_forall hnonneg)
  have hcluster (b : ℝ) (hb : 1 < b) : ∃ c ∈ S, c ≤ b := by
    have hf : ∃ᶠ n : ℕ in atTop, normalizedGap n ∈ Set.Icc 0 b := by
      rw [Filter.frequently_atTop]
      intro k
      obtain ⟨n, hn, hsmall⟩ := normalizedGap_frequently_lt b hb k
      exact ⟨n, hn, hnonneg n, hsmall.le⟩
    obtain ⟨c, hc, φ, hφ, hlim⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) b)).tendsto_subseq' hf
    have hcS : c ∈ S := hlim.mapClusterPt.of_comp hφ.tendsto_atTop
    exact ⟨c, hcS, hc.2⟩
  have hne : S.Nonempty := by
    obtain ⟨c, hc, _⟩ := hcluster 2 (by norm_num)
    exact ⟨c, hc⟩
  have hinf : sInf S ∈ S := hclosed.csInf_mem hne hbdd
  have hinf_nonneg : 0 ≤ sInf S :=
    isClosed_Ici.mem_of_mapClusterPt hinf (Filter.Eventually.of_forall hnonneg)
  have hinf_le : sInf S ≤ 1 := by
    by_contra h
    have hlt : 1 < sInf S := lt_of_not_ge h
    let b : ℝ := (sInf S + 1) / 2
    have hb : 1 < b := by dsimp [b]; linarith
    obtain ⟨c, hc, hcb⟩ := hcluster b hb
    have hInfC : sInf S ≤ c := csInf_le hbdd hc
    dsimp [b] at hcb
    linarith
  obtain ⟨n, hn, hlim⟩ := MapClusterPt.tendsto_subseq hinf
  exact ⟨sInf S, ⟨hinf_nonneg, hinf_le⟩, n, hn, by simpa only [Function.comp_def] using hlim⟩

/-- The elementary two-sided benchmark for the gap liminf and limsup. -/
theorem normalized_gaps_straddle_one :
    (∀ B : ℝ, B < 1 → ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n) ∧
    (∀ B : ℝ, 1 < B → ∀ N : ℕ, ∃ n ≥ N, normalizedGap n < B) :=
  ⟨normalizedGap_frequently_gt, normalizedGap_frequently_lt⟩

#print axioms exists_cluster_in_unit_interval
#print axioms normalized_gaps_straddle_one
#print axioms normalizedGap_frequently_lt
#print axioms eventual_prime_lower_of_gap_lower
#print axioms not_eventually_prime_lower_above_one
#print axioms nonprime_weight_summable
#print axioms prime_image_eq
#print axioms mertens_le_prime_weights_add_constant

end Erdos5BoundsUpper
/- ## Results for the exact specification -/

open Filter Set
open scoped Topology

namespace Erdos5

/-- For every `B < 1`, gaps above `B * log n` occur arbitrarily late. -/
theorem normalizedGap_frequently_gt_of_lt_one (B : ℝ) (hB : B < 1) :
    ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n :=
  Erdos5BoundsLower.normalizedGap_frequently_gt B hB

/-- For every `B > 1`, gaps below `B * log n` occur arbitrarily late. -/
theorem normalizedGap_frequently_lt_of_one_lt (B : ℝ) (hB : 1 < B) :
    ∀ N : ℕ, ∃ n ≥ N, normalizedGap n < B :=
  Erdos5BoundsUpper.normalizedGap_frequently_lt B hB

/-- A finite normalized-gap subsequential limit belongs to `[0,1]`.  This
strengthens `exists_bounded_subsequential_limit`, but does not identify the
limit or show it is zero. -/
theorem exists_subsequential_limit_in_unit_interval :
    ∃ C : ℝ, C ∈ Set.Icc 0 1 ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) :=
  Erdos5BoundsUpper.exists_cluster_in_unit_interval

/-- The exact finite-limit-point set meets `[0,1]`. -/
theorem exists_cluster_point_in_unit_interval :
    ∃ C ∈ limitPointSet, C ∈ Set.Icc 0 1 := by
  obtain ⟨C, hC, n, hn, hlim⟩ := exists_subsequential_limit_in_unit_interval
  refine ⟨C, ?_, hC⟩
  exact (show Tendsto (normalizedGap ∘ n) atTop (𝓝 C) from hlim).mapClusterPt.of_comp
    hn.tendsto_atTop

/-- The cofinal liminf and limsup lie on opposite sides of 1 (possibly equal). -/
theorem normalized_gaps_straddle_one :
    (∀ B : ℝ, B < 1 → ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n) ∧
    (∀ B : ℝ, 1 < B → ∀ N : ℕ, ∃ n ≥ N, normalizedGap n < B) :=
  ⟨normalizedGap_frequently_gt_of_lt_one, normalizedGap_frequently_lt_of_one_lt⟩

/-- If the normalized gaps are eventually bounded above, there is an actual
finite normalized-gap subsequential limit in `[1,M]`. -/
theorem finite_large_cluster_of_eventually_bounded (M : ℝ)
    (hbound : ∀ᶠ n : ℕ in atTop, normalizedGap n ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ C ≤ M ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) :=
  Erdos5BoundsLower.finite_large_cluster_of_eventually_bounded M hbound

/-- Either normalized gaps are cofinally unbounded, or they have a finite
subsequential limit at least 1.  The theorem does not pick an alternative. -/
theorem unbounded_or_finite_cluster_ge_one :
    (∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n) ∨
      (∃ C : ℝ, 1 ≤ C ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)) :=
  Erdos5BoundsLower.unbounded_or_finite_cluster_ge_one

#print axioms normalizedGap_frequently_gt_of_lt_one
#print axioms normalizedGap_frequently_lt_of_one_lt
#print axioms exists_subsequential_limit_in_unit_interval
#print axioms exists_cluster_point_in_unit_interval
#print axioms normalized_gaps_straddle_one
#print axioms finite_large_cluster_of_eventually_bounded
#print axioms unbounded_or_finite_cluster_ge_one

end Erdos5
