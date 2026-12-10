/-
Copyright (c) 2026 Math Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Inc
-/
import FormalConjecturesUtil

/-!
# Arithmetic preliminaries for prime reciprocal mass

This file collects the exact divisor identities, factorial decompositions, and bounded-error
Mertens estimate used later in the normalization and tail-sum arguments.

## Main statements

* `mertensEstimate`
-/

open scoped ArithmeticFunction BigOperators

namespace Erdos970.Mertens31

noncomputable def mertensPartialSum (t : ℕ) : ℝ := (Finset.Icc 1 t).sum fun q => Λ q / (q : ℝ)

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

end Erdos970.Mertens31

namespace Erdos970.Mertens31

open Finset Real MeasureTheory
open scoped ArithmeticFunction BigOperators

private lemma mertens_sum_Icc_zero (n : ℕ) :
    (Icc 0 n).sum (fun m ↦ Λ m / (m:ℝ)) = mertensPartialSum n := by
  rw [mertensPartialSum, ← add_sum_Ioc_eq_sum_Icc (f := fun m : ℕ ↦ Λ m / (m:ℝ)) (Nat.zero_le n)]
  simp [show Ioc 0 n = Icc 1 n from rfl]

/-- One-sided Mertens theorem for an arbitrary subset of a logarithmic prime shell.
The implied constant is absolute; uniform in both cutoffs and in the chosen primes. -/
theorem loglog_shell_mass : ∃ A : ℝ, 0 < A ∧ ∀ {u v : ℕ}, 2 ≤ u → u ≤ v →
    ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime ∧ u < p ∧ p ≤ v) →
      ∑ p ∈ P, (1:ℝ) / p ≤ Real.log (Real.log v) - Real.log (Real.log u) + A / Real.log u := by
  obtain ⟨C,hC,hMC⟩ := mertensEstimate
  refine ⟨2*C,by positivity,?_⟩
  intro u v hu huv P hP
  have huo : (1:ℝ) < u := by exact_mod_cast hu
  have huvR : (u:ℝ) ≤ v := by exact_mod_cast huv
  have hvo := lt_of_lt_of_le huo huvR
  have hulog := Real.log_pos huo
  have hvlog := Real.log_pos hvo
  have hsub : P ⊆ Ioc u v := fun p hp ↦ mem_Ioc.mpr (hP p hp).2
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  let c : ℕ → ℝ := fun m ↦ Λ m / (m:ℝ)
  have hdiff : ∀ x ∈ Set.Icc (u:ℝ) v, DifferentiableAt ℝ f x := by
    intro x hx
    have hxo := huo.trans_le hx.1
    dsimp [f]
    fun_prop (disch := grind [Real.log_pos])
  have hpos {x : ℝ} (hx : x ∈ Set.Icc (u:ℝ) v) : 1 < x := huo.trans_le hx.1
  have hcont₁ : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Set.Icc (u:ℝ) v) := by
    fun_prop (disch := grind [Real.log_pos])
  have hcont₂ : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Set.Icc (u:ℝ) v) := by
    intro x hx
    have : x ≠ 0 := by linarith [hpos hx]
    have : log x ^ 2 ≠ 0 := pow_ne_zero _ (log_pos (hpos hx)).ne'
    fun_prop
  have hdf : deriv f = fun t ↦ -(t⁻¹ / Real.log t ^ 2) := by ext t; simp [f,deriv_inv_log_apply,neg_div]
  have hdi : IntegrableOn (deriv f) (Set.Icc (u:ℝ) v) := by
    rw [hdf]; exact hcont₂.neg.integrableOn_Icc
  have hM t (ht : t ∈ Set.Icc (u:ℝ) v) : mertensPartialSum ⌊t⌋₊ ≤ Real.log t + C := by
    have htu := Nat.le_floor ht.1
    have := (abs_le.mp (hMC (hu.trans htu))).2
    have htl := Real.log_le_log (by exact_mod_cast show 0 < ⌊t⌋₊ by omega) (Nat.floor_le (by linarith [ht.1] : 0 ≤ t))
    linarith
  have hintM : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ / log t ^ 2 * mertensPartialSum ⌊t⌋₊) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huvR]
    simp_rw [← mertens_sum_Icc_zero]
    exact integrableOn_mul_sum_Icc _ (by positivity) hcont₂.integrableOn_Icc
  have hint₁ : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ / log t) volume (u:ℝ) v := (intervalIntegrable_iff_integrableOn_Icc_of_le huvR).mpr hcont₁.integrableOn_Icc
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ / log t^2) volume (u:ℝ) v := (intervalIntegrable_iff_integrableOn_Icc_of_le huvR).mpr hcont₂.integrableOn_Icc
  have hintBound : ∫ t in (u:ℝ)..v, t⁻¹ / log t ^ 2 * mertensPartialSum ⌊t⌋₊ ≤
      log (log v) - log (log u) + C * ((log (u:ℝ))⁻¹ - (log (v:ℝ))⁻¹) := by
    rw [← integral_inv_div_log huo hvo, ← integral_inv_div_log_sq huo hvo,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint₁ (hint₂.const_mul C)]
    apply intervalIntegral.integral_mono_on huvR hintM (hint₁.add (hint₂.const_mul C))
    intro t ht
    have htlog := log_pos (hpos ht)
    calc
      _ ≤ t⁻¹ / log t^2 * (Real.log t + C) := mul_le_mul_of_nonneg_left (hM t ht) (div_nonneg (inv_nonneg.mpr (by linarith [hpos ht])) (sq_nonneg _))
      _ = _ := by field_simp
  have hvC := (abs_le.mp (hMC (hu.trans huv))).2
  have huC := (abs_le.mp (hMC hu)).1
  calc
    ∑ p ∈ P, (1:ℝ) / p = ∑ m ∈ P, f (m:ℝ) * c m := by
      refine sum_congr rfl fun m hm ↦ ?_
      have hp := (hP m hm).1
      have hml : Real.log (m:ℝ) ≠ 0 := ne_of_gt (log_pos (mod_cast hp.one_lt))
      simp [f,c,ArithmeticFunction.vonMangoldt_apply_prime hp,field]
    _ ≤ ∑ m ∈ Ioc u v, f (m:ℝ) * c m := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro m hm nh
      have hml : 1 < (m:ℝ) := mod_cast show 1 < m by have := mem_Ioc.mp hm; omega
      exact mul_nonneg (inv_nonneg.mpr (log_pos hml).le) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    _ = f v * mertensPartialSum v - f u * mertensPartialSum u +
       ∫ t in (u:ℝ)..v, t⁻¹ / log t ^ 2 * mertensPartialSum ⌊t⌋₊ := by
      rw [sum_mul_eq_sub_sub_integral_mul' c huv hdiff hdi, ← intervalIntegral.integral_of_le huvR]
      simp only [c, mertens_sum_Icc_zero, hdf, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add]
    _ ≤ _ := by
      have hB : f v * mertensPartialSum v ≤ 1 + C/(log (v:ℝ)) := by
        dsimp [f]; field_simp; linarith
      have hA : 1 - C/(log (u:ℝ)) ≤ f u * mertensPartialSum u := by
        dsimp [f]; field_simp; linarith
      simp only [div_eq_mul_inv] at hA hB hintBound ⊢
      linarith

end Erdos970.Mertens31

