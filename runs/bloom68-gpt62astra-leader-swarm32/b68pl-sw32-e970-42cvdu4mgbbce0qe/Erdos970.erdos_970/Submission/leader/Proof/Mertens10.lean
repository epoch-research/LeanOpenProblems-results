/-
Copyright (c) 2026 Math Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Inc
-/
import FormalConjecturesUtil
/-!
# Arithmetic preliminaries for primitive sets above `x`

This file collects the exact divisor identities, factorial decompositions, and bounded-error
Mertens estimate used later in the normalization and tail-sum arguments.

## Main statements

* `mertensEstimate`
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open scoped ArithmeticFunction BigOperators

namespace Erdos970.Mertens10

/-- Partial sums of `Λ(q) / q`. -/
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

private lemma mertens_succ (n : ℕ) : mertensPartialSum (n+1) =
    mertensPartialSum n + Λ (n+1)/(n+1 : ℕ) := by
  simp only [mertensPartialSum, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1)]
  rw [Finset.sum_insert (by simp), add_comm]

/-- Abel's summation upper estimate, with the boundary-error correction kept to allow
    arbitrary extreme oscillations in `mertensPartialSum n - log n`. -/
private lemma weighted_partial {C : ℝ} (hC : ∀ ⦃n : ℕ⦄, 2 ≤ n →
    |mertensPartialSum n - Real.log n| ≤ C) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, Λ n / n / Real.log n ≤
      Real.log (Real.log b) - Real.log (Real.log a) +
      (mertensPartialSum b - Real.log b - C) / Real.log b -
      (mertensPartialSum a - Real.log a - C) / Real.log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    have hn : 2 ≤ n := ha.trans han
    let l : ℝ := Real.log n
    let L : ℝ := Real.log ((n+1 : ℕ) : ℝ)
    have hl : 0 < l := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n+1))
    have hmono : l ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast n.le_succ)
    have hbase : (L-l)/L ≤ Real.log L - Real.log l := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hl hL)
      rw [Real.log_div hl.ne' hL.ne'] at hlog
      rw [sub_div, div_self hL.ne']
      linarith
    have hEP : mertensPartialSum n - l - C ≤ 0 := by
      have hu := (abs_le.mp (hC hn)).2
      dsimp only [l]; linarith
    have herr : (mertensPartialSum n-l-C)/l ≤ (mertensPartialSum n-l-C)/L := by
      exact (div_le_div_iff₀ hl hL).mpr (mul_le_mul_of_nonpos_left hmono hEP)
    have hsucc : mertensPartialSum (n+1) = mertensPartialSum n + Λ (n+1)/(n+1 : ℕ) := mertens_succ n
    have hstep : (mertensPartialSum n-l-C)/l + Λ (n+1)/(n+1 : ℕ)/L ≤
        Real.log L - Real.log l + (mertensPartialSum (n+1)-L-C)/L := calc
      _ ≤ (mertensPartialSum n-l-C)/L + Λ (n+1)/(n+1 : ℕ)/L := by linarith
      _ = (L-l)/L + (mertensPartialSum (n+1)-L-C)/L := by rw [hsucc]; ring
      _ ≤ _ := by linarith
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one han, Finset.sum_insert (by simp)]
    dsimp only [L,l] at hstep
    linarith

/-- Uniform upper Mertens bound in sieve-tail form, directly on any prescribed prime subset.
    In particular the main term is `log β − log α` on a `(X^α, X^β]` band. -/
theorem prime_sum_inv_le : ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℕ) (P : Finset ℕ),
    2 ≤ a → a ≤ b → (∀ p ∈ P, p.Prime ∧ a < p ∧ p ≤ b) →
    ∑ p ∈ P, (p : ℝ)⁻¹ ≤ Real.log (Real.log b) - Real.log (Real.log a) + C / Real.log a := by
  obtain ⟨C,hCp,hC⟩ := mertensEstimate
  refine ⟨2*C, by positivity, ?_⟩
  intro a b P ha hab hP
  have hsub : P ⊆ Finset.Ioc a b := fun p hp => Finset.mem_Ioc.mpr (hP p hp).2
  have halog : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hblog : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlo := (abs_le.mp (hC ha)).1
  have hhi := (abs_le.mp (hC (ha.trans hab))).2
  calc
    ∑ p ∈ P, (p : ℝ)⁻¹ = ∑ p ∈ P, Λ p / p / Real.log p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast (hP p hp).1.one_lt)
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hP p hp).1]; field_simp
    _ ≤ ∑ p ∈ Finset.Ioc a b, Λ p / p / Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
        have hlog := Real.log_natCast_nonneg p
        exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) hlog
    _ ≤ _ := (weighted_partial hC ha hab).trans ?_
  have hb' : (mertensPartialSum b - Real.log b - C)/Real.log b ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hblog.le
  have ha' : -(2*C)/Real.log a ≤ (mertensPartialSum a - Real.log a - C)/Real.log a :=
    div_le_div_of_nonneg_right (by linarith) halog.le
  rw [neg_div] at ha'
  have := neg_le_neg ha'
  rw [neg_neg] at this
  grw [sub_eq_add_neg _ ((mertensPartialSum a - Real.log a - C)/Real.log a), hb', this]
  ring_nf
  exact le_rfl

/-- A version with real cutoffs as is convenient when the endpoints are powers of `k`. -/
theorem prime_sum_inv_le_real : ∃ C : ℝ, 0 < C ∧ ∀ (A B : ℝ) (P : Finset ℕ),
    4 ≤ A → A ≤ B → (∀ p ∈ P, p.Prime ∧ A < p ∧ (p : ℝ) ≤ B) →
    ∑ p ∈ P, (p : ℝ)⁻¹ ≤ Real.log (Real.log B) - Real.log (Real.log A) + C / Real.log A := by
  obtain ⟨C,hCpos,hC⟩ := prime_sum_inv_le
  refine ⟨2*(C+Real.log 2), by positivity, ?_⟩
  intro A B P hA hAB hP
  let a := ⌊A⌋₊
  let b := ⌊B⌋₊
  have ha : 2 ≤ a := Nat.le_floor (by norm_num; linarith)
  have hab : a ≤ b := Nat.floor_mono hAB
  have h' := hC a b P ha hab (fun p hp => ⟨(hP p hp).1,
    Nat.floor_lt (by linarith) |>.2 (hP p hp).2.1, Nat.le_floor (hP p hp).2.2⟩)
  have haR : 1 < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hloga : 0 < Real.log a := Real.log_pos haR
  have hbb : Real.log (Real.log b) ≤ Real.log (Real.log B) := Real.log_le_log (Real.log_pos hbR)
    (Real.log_le_log (by linarith) (Nat.floor_le (by linarith)))
  have h01 : A ≤ 2*a := by
    have h := Nat.lt_floor_add_one A; change A < (a : ℝ) + 1 at h
    linarith
  have h02 : Real.log A ≤ Real.log 2 + Real.log a := by
    rw [← Real.log_mul (by norm_num) (by linarith : (a:ℝ)≠0)]
    exact Real.log_le_log (by linarith) h01
  have htwo : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) (by exact_mod_cast ha)
  have hdiff : Real.log (Real.log A) - Real.log (Real.log a) ≤ Real.log 2 / Real.log a := by
    rw [← Real.log_div hlogA.ne' hloga.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hlogA hloga)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hloga]; field_simp; linarith
  have hscale : (C+Real.log 2)/Real.log a ≤ 2*(C+Real.log 2)/Real.log A := by
    apply (div_le_div_iff₀ hloga hlogA).mpr
    nlinarith [mul_nonneg (show 0 ≤ C+Real.log 2 by positivity) (by linarith : 0 ≤ 2*Real.log a - Real.log A)]
  rw [add_div] at hscale
  linarith

/-- Sharp upper reciprocal mass on a real power band, with a uniform error term. -/
theorem prime_rpow_band : ∃ C : ℝ, 0 < C ∧ ∀ (X α β : ℝ) (P : Finset ℕ),
    1 < X → 0 < α → α ≤ β → 4 ≤ X ^ α →
    (∀ p ∈ P, p.Prime ∧ X ^ α < p ∧ (p : ℝ) ≤ X ^ β) →
    ∑ p ∈ P, (p : ℝ)⁻¹ ≤ Real.log (β/α) + C / (α * Real.log X) := by
  obtain ⟨C,hCpos,hC⟩ := prime_sum_inv_le_real
  refine ⟨C,hCpos,?_⟩
  intro X α β P hX hα hαβ h4 hP
  have h := hC _ _ _ h4 (Real.rpow_le_rpow_of_exponent_le hX.le hαβ) hP
  simp only [Real.log_rpow (by linarith : 0<X),
    Real.log_mul (hα.trans_le hαβ).ne' (Real.log_pos hX).ne',
    Real.log_mul hα.ne' (Real.log_pos hX).ne'] at h
  rw [Real.log_div (hα.trans_le hαβ).ne' hα.ne']
  linarith

private noncomputable def kernel (x : ℝ) := 3*x - 2*x^2
private noncomputable def kernelP (x : ℝ) := 3/2*x^2 - 2/3*x^3

private lemma kernel_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ kernel x := by
  dsimp [kernel]; nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]

private lemma kernel_step {T C u v e : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) (hΔ : T*(v-u) ≤ 1) (he : |e| ≤ C) :
    T*((v-u)*kernel v - (kernelP v - kernelP u)) + e*(kernel u - kernel v) ≤
      (3*C+2)*(v-u) := by
  have h₀ : 0 ≤ v-u := by linarith
  have h : |kernel u-kernel v| ≤ 3*(v-u) := by
    rw [show kernel u-kernel v=(v-u)*(2*u+2*v-3) by dsimp [kernel]; ring, abs_mul, abs_of_nonneg h₀]
    have := mul_le_mul_of_nonneg_left (show |2*u+2*v-3| ≤ 3 by rw [abs_le]; constructor <;> linarith) h₀
    linarith
  have he' : e*(kernel u-kernel v) ≤ C*(3*(v-u)) :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h0 : T*((v-u)^2) ≤ v-u := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hΔ)]
  have h1 : (v-u)*kernel v-(kernelP v-kernelP u) = (v-u)^2 * (3/2-2*v+(2/3)*(v-u)) := by dsimp [kernel,kernelP]; ring
  rw [h1, ← mul_assoc]
  have := mul_le_mul_of_nonneg_left (show 3/2-2*v+(2/3)*(v-u) ≤ 2 by linarith) (show 0 ≤ T*(v-u)^2 by positivity)
  linarith

/-- The weighted prime profile occurring in the triangular orthogonal Selberg lower sieve.
The leading constant `5/6` is exact, and the finite logarithmic error is uniform over subsets. -/
theorem selberg_prime_profile_le : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (P : Finset ℕ),
    2 ≤ R → (∀ p ∈ P, p.Prime ∧ p ≤ R) →
    ∑ p ∈ P, (3*(Real.log p/Real.log R)^2 - 2*(Real.log p/Real.log R)^3)/(p:ℝ)
      ≤ 5/6 + C/Real.log R := by
  obtain ⟨C,hCpos,hC⟩ := mertensEstimate
  refine ⟨4*C+2, by positivity, ?_⟩
  intro R P hR hP
  let T := Real.log R
  have hT : 0 < T := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  let u := fun k : ℕ => Real.log k/T
  let E := fun k : ℕ => mertensPartialSum k - Real.log k
  have hE (k : ℕ) (hk : 1 ≤ k) : |E k| ≤ C := by
    rcases eq_or_lt_of_le hk with h|h
    · subst k; simpa [E,mertensPartialSum] using hCpos.le
    exact hC h
  have hu (k : ℕ) (hk : k ≤ R) : 0 ≤ u k ∧ u k ≤ 1 := by
    refine ⟨div_nonneg (Real.log_natCast_nonneg k) hT.le, (div_le_one hT).mpr ?_⟩
    obtain rfl|hkpos := eq_zero_or_pos k
    · simp [hT.le]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hk)
  have hsum (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ R) :
      ∑ m ∈ Finset.Ioc 1 n, (Λ m / m)*kernel (u m) ≤
      T*kernelP (u n) + E n*kernel (u n) + (3*C+2)*u n := by
    induction n, hn using Nat.le_induction with
    | base => simp [kernel,kernelP,u]
    | succ n hn ih =>
      have hnR : n ≤ R := by omega
      have hnn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hstep : T*(u (n+1)-u n) = Real.log ((n+1 : ℕ):ℝ)-Real.log n := by
        dsimp [u]; field_simp
      have hlog : Real.log ((n+1 : ℕ):ℝ)-Real.log n ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < ((n+1 : ℕ):ℝ)) hnn)
        rw [Real.log_div (by positivity) hnn.ne'] at this
        refine this.trans ?_
        rw [sub_le_iff_le_add, div_le_iff₀ hnn]; push_cast; linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
      have hker := kernel_step hT hCpos.le (hu n hnR).1
        (div_le_div_of_nonneg_right (Real.log_le_log hnn (by exact_mod_cast n.le_succ)) hT.le)
        (hu _ hn').2 (hstep.le.trans hlog) (hE n hn)
      have hcoef : Λ (n+1)/(n+1 : ℕ) = T*(u (n+1)-u n) + E (n+1) - E n := by
        rw [hstep]; dsimp [E]; rw [mertens_succ]; ring
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hn, Finset.sum_insert (by simp), hcoef]
      linarith [ih hnR]
  have hval : u R = 1 := div_self hT.ne'
  have hhi := (abs_le.mp (hE R (by omega))).2
  have hx : ∑ m ∈ Finset.Ioc 1 R, Λ m / (m:ℝ)*kernel (u m) ≤ T*(5/6)+(4*C+2) := by
    calc
      _ ≤ T * kernelP 1 + E R * kernel 1 + (3*C+2)*1 := by simpa [hval] using hsum R (by omega) le_rfl
      _ ≤ _ := by norm_num [kernel,kernelP]; linarith
  change _ ≤ 5/6 + (4*C+2)/T
  rw [← mul_le_mul_iff_right₀ hT, Finset.mul_sum, mul_add, mul_div_cancel₀ _ hT.ne']
  refine le_trans ?_ hx
  change ∑ x ∈ P, T * ((3*(u x)^2-2*(u x)^3)/x) ≤ _
  calc
    _ = ∑ p ∈ P, Λ p/(p:ℝ)*kernel (u p) := by
      apply Finset.sum_congr rfl; intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hP p hp).1]
      simp only [u,kernel]; field_simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_Ioc.mpr ⟨(hP p hp).1.one_lt,(hP p hp).2⟩)
      (fun p hp _ => mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (kernel_nonneg (hu p (Finset.mem_Ioc.mp hp).2).1 (hu p (Finset.mem_Ioc.mp hp).2).2))

open Filter

/-- Uniform Mertens tail bound under a cardinal rather than an upper-prime cutoff. -/
theorem prime_card_tail {α η : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hη : Real.log (1/α) < η) :
    ∀ᶠ k : ℕ in atTop, ∀ P : Finset ℕ, P.card ≤ k →
      (∀ p ∈ P, p.Prime ∧ (k:ℝ)^α < p) → ∑ p ∈ P, (p:ℝ)⁻¹ ≤ η := by
  classical
  obtain ⟨C,_,hC⟩ := prime_rpow_band
  let β := (1+α*Real.exp η)/2
  have hβ : 1 < β := by
    have hx := (Real.log_lt_iff_lt_exp (by positivity : 0 < 1/α)).mp hη
    have h := (div_lt_iff₀ hα).mp hx
    dsimp [β]; nlinarith
  have hβ' : Real.log (β/α) < η := by
    apply (Real.log_lt_iff_lt_exp (div_pos (by linarith) hα)).mpr
    apply (div_lt_iff₀ hα).mpr
    dsimp [β] at *; nlinarith
  have hk : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ k : ℕ in atTop, 4 ≤ (k:ℝ)^α := ((tendsto_rpow_atTop hα).comp hk).eventually_ge_atTop 4
  have he1 : Tendsto (fun k:ℕ => C/(α*Real.log k)) atTop (nhds 0) :=
    (Tendsto.const_mul_atTop hα (Real.tendsto_log_atTop.comp hk)).const_div_atTop C
  have he2 : Tendsto (fun k:ℕ => (k:ℝ)^(1-β)) atTop (nhds 0) := by
    rw [show 1-β = -(β-1) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp hk
  have he : ∀ᶠ k : ℕ in atTop, C / (α*Real.log k) + (k:ℝ)^(1-β) < η - Real.log (β/α) :=
    Tendsto.eventually_lt_const (by linarith : (0:ℝ)+0 < η-Real.log (β/α)) (he1.add he2)
  filter_upwards [hlarge,he,hk.eventually_gt_atTop 1] with k hk4 hrem hk1 P hc hp
  let I : Finset ℕ := P.filter fun p => (p:ℝ) ≤ (k:ℝ)^β
  let J : Finset ℕ := P.filter fun p => ¬ (p:ℝ) ≤ (k:ℝ)^β
  have hI := hC _ _ _ I hk1 hα (hα1.trans hβ.le) hk4 (fun p hp' => by
    obtain ⟨hpP,hpb⟩ := Finset.mem_filter.mp hp'
    exact ⟨(hp p hpP).1,(hp p hpP).2,hpb⟩)
  have hkp : 0 < (k:ℝ) := by linarith
  have hJ : ∑ p ∈ J, (p:ℝ)⁻¹ ≤ (k:ℝ)^(1-β) := calc
    _ ≤ ∑ _ ∈ J, ((k:ℝ)^β)⁻¹ := Finset.sum_le_sum fun p hp' => by
      apply inv_anti₀ (by positivity); exact (lt_of_not_ge (Finset.mem_filter.mp hp').2).le
    _ = (J.card:ℝ) / (k:ℝ)^β := by simp [div_eq_mul_inv]
    _ ≤ (k:ℝ)/(k:ℝ)^β := div_le_div_of_nonneg_right (by exact_mod_cast ((Finset.card_filter_le ..).trans hc : J.card ≤ k)) (by positivity)
    _ = _ := by rw [Real.rpow_sub hkp, Real.rpow_one]
  have hsum := Finset.sum_filter_add_sum_filter_not P (fun p => (p:ℝ) ≤ (k:ℝ)^β) (fun p => (p:ℝ)⁻¹)
  change (∑ p ∈ I, (p:ℝ)⁻¹) + (∑ p ∈ J, (p:ℝ)⁻¹) = _ at hsum
  linarith

end Erdos970.Mertens10
#print axioms Erdos970.Mertens10.prime_card_tail
