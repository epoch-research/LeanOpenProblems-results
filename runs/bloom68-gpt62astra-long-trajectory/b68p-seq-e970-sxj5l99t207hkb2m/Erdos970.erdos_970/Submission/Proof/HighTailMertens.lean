/-
Copyright (c) 2026 Math Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original Mertens argument: Math Inc, LeanPool.Erdos1196.PreliminariesMertens.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev

/-! # A bounded-error Mertens estimate for finite intervals

This is the factorial argument from `LeanPool.Erdos1196.PreliminariesMertens`,
using the sum of logarithms directly, without defining the fractional-error term.
No other results about primitive sets are needed here.
-/

namespace Erdos970.Research.Brun.HighTail

open Finset
open scoped ArithmeticFunction BigOperators

/-- Compare the sum of logarithms (the log of the factorial) to the integral
from `1` to `t`, and to the sum of `t` copies of `log t`. -/
private lemma log_sum_bounds {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) * (Real.log t - 1) ≤ ∑ n ∈ Ioc 0 t, Real.log n ∧
      (∑ n ∈ Ioc 0 t, Real.log n) ≤ (t : ℝ) * Real.log t := by
  constructor
  · have hmono : MonotoneOn Real.log (Set.Icc ((1 : ℕ) : ℝ) (t : ℝ)) :=
      fun x hx y _ hxy => Real.log_le_log (lt_of_lt_of_le (by norm_num) hx.1) hxy
    have h := MonotoneOn.integral_le_sum_Ico (f := Real.log) ht hmono
    rw [integral_log, sum_Ico_add' (fun n : ℕ => Real.log n) 1 t 1] at h
    have hsub : Ico (1 + 1) (t + 1) ⊆ Ioc 0 t := by
      intro n hn
      simp only [mem_Ico, mem_Ioc] at hn ⊢
      omega
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => Real.log n) hsub
      (fun n _ _ => Real.log_natCast_nonneg n)
    simp only [Nat.cast_one, Real.log_one, mul_zero, sub_zero] at h
    linarith only [h, hle]
  · calc
      _ ≤ ∑ _n ∈ Ioc 0 t, Real.log t := sum_le_sum fun n hn =>
        Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1) (by exact_mod_cast (mem_Ioc.mp hn).2)
      _ = _ := by simp

/-- Count multiples using integer quotients, then replace the quotients by real
ones. The error before dividing by `t` is at most `ψ(t)`. -/
private lemma partial_bounds {t : ℕ} (ht : 1 ≤ t) :
    Real.log t - 1 ≤ ∑ n ∈ Ioc 0 t, Λ n / (n : ℝ) ∧
      (∑ n ∈ Ioc 0 t, Λ n / (n : ℝ)) ≤ Real.log t + (Real.log 4 + 4) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hfac : (∑ n ∈ Ioc 0 t, Λ n * ((t / n : ℕ) : ℝ)) =
      ∑ n ∈ Ioc 0 t, Real.log n := by
    simpa [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log] using
      (ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt t).symm
  have hmul : (t : ℝ) * (∑ n ∈ Ioc 0 t, Λ n / (n : ℝ)) =
      ∑ n ∈ Ioc 0 t, Λ n * ((t : ℝ) / n) := by
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have h₁ : (∑ n ∈ Ioc 0 t, Λ n * ((t / n : ℕ) : ℝ)) ≤
      ∑ n ∈ Ioc 0 t, Λ n * ((t : ℝ) / n) :=
    sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have h₂ : (∑ n ∈ Ioc 0 t, Λ n * ((t : ℝ) / n)) ≤
      ∑ n ∈ Ioc 0 t, Λ n * (((t / n : ℕ) : ℝ) + 1) := by
    refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
    simpa only [Nat.floor_div_eq_div] using (Nat.lt_floor_add_one ((t : ℝ) / n)).le
  simp_rw [mul_add, mul_one] at h₂
  rw [sum_add_distrib, hfac, ← hmul] at h₂
  rw [hfac, ← hmul] at h₁
  obtain ⟨hlo, hhi⟩ := log_sum_bounds ht
  have hcheb : (∑ n ∈ Ioc 0 t, Λ n) ≤ (Real.log 4 + 4) * t := by
    simpa [Chebyshev.psi] using Chebyshev.psi_le_const_mul_self (x := (t : ℝ)) (by positivity)
  exact ⟨(le_of_mul_le_mul_left (hlo.trans h₁) htR),
    le_of_mul_le_mul_left (by linarith only [h₂, hcheb, hhi]) htR⟩

/-- Bounded-error Mertens estimate for the natural interval `(u,v]`. -/
theorem mangoldt_interval_estimate {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    |(∑ n ∈ Ioc u v, Λ n / (n : ℝ)) - (Real.log v - Real.log u)| ≤ Real.log 4 + 5 := by
  obtain ⟨hlu, hhu⟩ := partial_bounds hu
  obtain ⟨hlv, hhv⟩ := partial_bounds (hu.trans huv)
  have hsplit := sum_Ioc_consecutive (fun n : ℕ => Λ n / (n : ℝ)) (Nat.zero_le u) huv
  exact abs_le.mpr ⟨by linarith only [hsplit, hhu, hlv], by linarith only [hsplit, hhv, hlu]⟩

/-- Multiply a reciprocal prime sum by the log of its lower endpoint, then
majorize it by the sum of `Λ(n)/n` on the whole interval. -/
theorem log_mul_prime_mass_le {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ u < p ∧ p ≤ v) :
    Real.log u * (∑ p ∈ P, (p : ℝ)⁻¹) ≤ Real.log v - Real.log u + (Real.log 4 + 5) := by
  calc
    _ = ∑ p ∈ P, Real.log u * (p : ℝ)⁻¹ := mul_sum ..
    _ ≤ ∑ p ∈ P, Λ p / (p : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hP p hp).1, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast hu)
        (by exact_mod_cast (hP p hp).2.1.le)) (by positivity)
    _ ≤ ∑ n ∈ Ioc u v, Λ n / (n : ℝ) := sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_Ioc.mpr (hP p hp).2) (fun _ _ _ => by positivity)
    _ ≤ _ := by linarith only [(abs_le.mp (mangoldt_interval_estimate hu huv)).2]

end Erdos970.Research.Brun.HighTail
