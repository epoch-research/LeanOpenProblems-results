import Submission.Identities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Chebyshev

/-!
# Mertens Estimates and Exact Pointwise Hildebrand Identities for Erdős Problem 371

This module proves:
1. Monotonicity of `P` under divisibility (`d ∣ n → n ≠ 0 → P d ≤ P n`),
2. Exact Pointwise Hildebrand Identities for `smoothInd y n * Real.log n` and
   `bandInd y z n * Real.log n` using `ArithmeticFunction.vonMangoldt` (`Λ`) with zero error,
3. Bounded-error Mertens estimate `|∑_{m=1}^t Λ(m)/m - log t| ≤ log 4 + 5`,
4. Band sum bounds for `∑_{y < m ≤ z} Λ(m)/m` and `∑_{y < p ≤ z, p.Prime} 1/p`.
-/

open scoped ArithmeticFunction BigOperators
open Filter Topology Set

namespace Erdos371

/-- If `d ∣ n` and `n ≠ 0`, then `P d ≤ P n`. -/
lemma P_le_of_dvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) : P d ≤ P n := by
  rcases hd with ⟨k, rfl⟩
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hn
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hn
  rw [P_mul hd0 hk0]
  exact le_max_left (P d) (P k)

/-- Pointwise divisor invariance for `smoothInd`: for every `n ≠ 0` and every `d ∣ n`,
`smoothInd y n = if (P d : ℝ) ≤ y then smoothInd y (n / d) else 0`. -/
lemma smoothInd_eq_ite_div {y : ℝ} {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    smoothInd y n = if (P d : ℝ) ≤ y then smoothInd y (n / d) else 0 := by
  have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn))
  by_cases hPd : (P d : ℝ) ≤ y
  · rw [if_pos hPd]
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    rw [← smoothInd_mul_of_P_le hd0 hPd (n / d), hmul]
  · rw [if_neg hPd]
    have hPn : y < (P n : ℝ) :=
      lt_of_lt_of_le (not_le.mp hPd) (Nat.cast_le.mpr (P_le_of_dvd hn hd))
    exact smoothInd_eq_zero_of_gt hPn

/-- Exact von Mangoldt divisor sum `∑_{d ∈ n.divisors} Λ(d) = log n` for `n ≥ 1`. -/
lemma sum_divisors_vonMangoldt (n : ℕ) :
    ∑ d ∈ n.divisors, Λ d = Real.log (n : ℝ) :=
  ArithmeticFunction.vonMangoldt_sum

/-- Exact Pointwise Hildebrand Identity for `smoothInd`:
for ALL `n : ℕ` and `y : ℝ`, `smoothInd y n * log n = ∑_{d ∣ n, P d ≤ y} Λ(d) * smoothInd y (n / d)`. -/
theorem smoothInd_mul_log (y : ℝ) (n : ℕ) :
    smoothInd y n * Real.log (n : ℝ) =
      ∑ d ∈ n.divisors, (if (P d : ℝ) ≤ y then Λ d * smoothInd y (n / d) else 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← sum_divisors_vonMangoldt n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    rw [smoothInd_eq_ite_div hn hd_dvd]
    split_ifs <;> ring

/-- Exact Pointwise Hildebrand Identity for `bandInd`:
for ALL `n : ℕ` and `y ≤ z`, `bandInd y z n * log n` decomposes into divisors `d ∣ n` with
`y < P d ≤ z` (leaving `smoothInd z (n / d)`) and `P d ≤ y` (leaving `bandInd y z (n / d)`). -/
theorem bandInd_mul_log {y z : ℝ} (hyz : y ≤ z) (n : ℕ) :
    bandInd y z n * Real.log (n : ℝ) =
      ∑ d ∈ n.divisors,
        (if y < (P d : ℝ) ∧ (P d : ℝ) ≤ z then Λ d * smoothInd z (n / d)
         else if (P d : ℝ) ≤ y then Λ d * bandInd y z (n / d)
         else 0) := by
  rw [bandInd_eq_sub y z hyz n, sub_mul, smoothInd_mul_log z n, smoothInd_mul_log y n,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [bandInd_eq_sub y z hyz (n / d)]
  by_cases hdy : (P d : ℝ) ≤ y
  · have hdz : (P d : ℝ) ≤ z := hdy.trans hyz
    have hnot : ¬(y < (P d : ℝ) ∧ (P d : ℝ) ≤ z) := fun h => not_lt_of_ge hdy h.1
    rw [if_pos hdz, if_pos hdy, if_neg hnot, if_pos hdy]
    ring
  · by_cases hdz : (P d : ℝ) ≤ z
    · have hband : y < (P d : ℝ) ∧ (P d : ℝ) ≤ z := ⟨not_le.mp hdy, hdz⟩
      rw [if_pos hdz, if_neg hdy, if_pos hband]
      ring
    · have hnot : ¬(y < (P d : ℝ) ∧ (P d : ℝ) ≤ z) := fun h => hdz h.2
      rw [if_neg hdz, if_neg hdy, if_neg hnot, if_neg hdy]
      ring

/-- Partial sums of `Λ(q) / q`. -/
noncomputable def mertensPartialSum (t : ℕ) : ℝ :=
  (Finset.Icc 1 t).sum fun q => Λ q / (q : ℝ)

/-- The fractional-part correction in the factorial proof of Mertens' estimate. -/
private noncomputable def mertensFractionalError (t : ℕ) : ℝ :=
  (1 / (t : ℝ)) * ∑ m ∈ Finset.Icc 1 t, Λ m * ((t : ℝ) / m - ((t / m : ℕ) : ℝ))

private lemma one_div_mul_mul_natCast_div {a : ℝ} {t m : ℕ} (ht : t ≠ 0) :
    (1 / (t : ℝ)) * (a * ((t : ℝ) / m)) = a / (m : ℝ) := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  grind only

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

private lemma truncation_eq_fract {t m : ℕ} :
    ((t : ℝ) / m - ↑(t / m)) = Int.fract ((t : ℝ) / m) := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod]
  exact truncation_eq_mod_div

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

private lemma log_factorial_eq_sum_range (N : ℕ) :
    Real.log (Nat.factorial N) = ∑ i ∈ Finset.range N, Real.log ((i + 1 : ℕ) : ℝ) := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.log_prod]
  grind only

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

private lemma mertensFractionalError_nonneg {t : ℕ} (_ht : 1 ≤ t) :
    0 ≤ mertensFractionalError t := by
  rw [mertensFractionalError]
  exact mul_nonneg (one_div_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun m _ => by
      rw [truncation_eq_fract]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Int.fract_nonneg _))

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

/-- Explicit Mertens constant `C_M = log 4 + 5`. -/
noncomputable def mertensConst : ℝ := Real.log 4 + 5

lemma mertensConst_pos : 0 < mertensConst := by
  unfold mertensConst
  positivity

/-- Bounded-error Mertens' first theorem: `|∑_{q=1}^t Λ(q)/q - log t| ≤ log 4 + 5` for all `t ≥ 2`. -/
theorem abs_mertensPartialSum_sub_log_le {t : ℕ} (ht : 2 ≤ t) :
    |mertensPartialSum t - Real.log (t : ℝ)| ≤ mertensConst := by
  have ht1 : 1 ≤ t := by omega
  unfold mertensConst
  rw [mertensPartialSum_eq_log_factorial_div_add_fractional t]
  calc
    |Real.log (Nat.factorial t) / t + mertensFractionalError t - Real.log (t : ℝ)|
      = |(Real.log (Nat.factorial t) / t - Real.log (t : ℝ)) + mertensFractionalError t| := by
          congr 1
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

/-- Difference of `mertensPartialSum` over `Finset.Ioc a b` when `a ≤ b`. -/
lemma sum_Ioc_vonMangoldt_div_eq_sub {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ioc a b, Λ m / (m : ℝ) = mertensPartialSum b - mertensPartialSum a := by
  unfold mertensPartialSum
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext x; simp; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

/-- Upper and lower bounds for `∑_{a < m ≤ b} Λ(m)/m` for `2 ≤ a ≤ b`. -/
theorem abs_sum_Ioc_vonMangoldt_div_sub_log_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |∑ m ∈ Finset.Ioc a b, Λ m / (m : ℝ) - (Real.log (b : ℝ) - Real.log (a : ℝ))| ≤
      2 * mertensConst := by
  have hb : 2 ≤ b := ha.trans hab
  rw [sum_Ioc_vonMangoldt_div_eq_sub hab]
  calc
    |mertensPartialSum b - mertensPartialSum a - (Real.log (b : ℝ) - Real.log (a : ℝ))|
      = |(mertensPartialSum b - Real.log (b : ℝ)) - (mertensPartialSum a - Real.log (a : ℝ))| := by
          congr 1; ring
    _ ≤ |mertensPartialSum b - Real.log (b : ℝ)| + |mertensPartialSum a - Real.log (a : ℝ)| :=
        abs_sub _ _
    _ ≤ mertensConst + mertensConst :=
        add_le_add (abs_mertensPartialSum_sub_log_le hb) (abs_mertensPartialSum_sub_log_le ha)
    _ = 2 * mertensConst := by ring

theorem sum_Ioc_vonMangoldt_div_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ioc a b, Λ m / (m : ℝ) ≤
      Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst := by
  have h := (abs_le.mp (abs_sum_Ioc_vonMangoldt_div_sub_log_le ha hab)).2
  linarith

/-- Mertens upper bound on the reciprocal sum of primes in `(a, b]` for `2 ≤ a ≤ b`. -/
theorem sum_prime_Ioc_inv_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst) / Real.log (a : ℝ) := by
  have ha_gt_one : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) ha)
  have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt_one
  rw [le_div_iff₀ hlog_pos, Finset.sum_mul]
  calc
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) * Real.log (a : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Λ p / (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2, one_div_mul_eq_div]
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
        have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
        refine div_le_div_of_nonneg_right ?_ hp_pos.le
        exact Real.log_le_log ha_pos (Nat.cast_le.mpr (le_of_lt hp.1.1))
    _ ≤ ∑ m ∈ Finset.Ioc a b, Λ m / (m : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => ?_
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg m)
    _ ≤ Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst :=
        sum_Ioc_vonMangoldt_div_le ha hab

/-- The number of multiples of `d ≥ 1` in `Finset.Ico 1 X` is at most `X / d`. -/
lemma card_Ico_dvd_le (X : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Finset.Ico 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
  have hinj : Set.InjOn (fun n => n / d) ↑((Finset.Ico 1 X).filter (fun n => d ∣ n)) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    dsimp only at hdiv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, hdiv]
  have hmaps : Set.MapsTo (fun n => n / d)
      ↑((Finset.Ico 1 X).filter (fun n => d ∣ n))
      ↑(Finset.Icc 1 (X / d)) := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
    refine ⟨?_, Nat.div_le_div_right (le_of_lt hn.1.2)⟩
    exact Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd
  have hcard := Finset.card_le_card_of_injOn (fun n => n / d) hmaps hinj
  simpa using hcard

/-- Pointwise bound of `bandInd a b n` by prime divisors in `Finset.Ioc a b` for `1 ≤ a`. -/
lemma bandInd_le_sum_prime_Ioc {a b : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    bandInd (a : ℝ) (b : ℝ) n ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (if p ∣ n then (1 : ℝ) else 0) := by
  unfold bandInd
  split_ifs with hn hband
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · have hPn_gt : a < P n := Nat.cast_lt.mp hband.1
    have hPn_le : P n ≤ b := Nat.cast_le.mp hband.2
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      simp only [P_one] at hPn_gt
      omega
    have hmem : P n ∈ (Finset.Ioc a b).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hPn_gt, hPn_le⟩, prime_P hn2⟩
    have hdvd : P n ∣ n := P_dvd n
    calc
      (1 : ℝ) = (if P n ∣ n then (1 : ℝ) else 0) := by rw [if_pos hdvd]
      _ ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (if p ∣ n then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun p => if p ∣ n then (1 : ℝ) else 0)
          (fun p _ => by split_ifs <;> norm_num) hmem
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Mertens upper bound on the number of integers `n ∈ Ico 1 X` with `P n ∈ (a, b]`. -/
theorem sum_bandInd_le (X : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico 1 X, bandInd (a : ℝ) (b : ℝ) n ≤
      (X : ℝ) * ((Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst) / Real.log (a : ℝ)) := by
  have ha1 : 1 ≤ a := by omega
  calc
    ∑ n ∈ Finset.Ico 1 X, bandInd (a : ℝ) (b : ℝ) n
      ≤ ∑ n ∈ Finset.Ico 1 X,
          ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (if p ∣ n then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun n _ => bandInd_le_sum_prime_Ioc ha1 n
    _ = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
          ∑ n ∈ Finset.Ico 1 X, (if p ∣ n then (1 : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (X : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_filter] at hp
        have hcard : ∑ n ∈ Finset.Ico 1 X, (if p ∣ n then (1 : ℝ) else 0) =
            (((Finset.Ico 1 X).filter (fun n => p ∣ n)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp
        rw [hcard]
        have h1 : (((Finset.Ico 1 X).filter (fun n => p ∣ n)).card : ℝ) ≤ ((X / p : ℕ) : ℝ) := by
          exact_mod_cast card_Ico_dvd_le X hp.2.pos
        have h2 : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := Nat.cast_div_le
        linarith [h1, h2, show (X : ℝ) / (p : ℝ) = (X : ℝ) * ((1 : ℝ) / (p : ℝ)) by ring]
    _ = (X : ℝ) * ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (X : ℝ) * ((Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst) / Real.log (a : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_prime_Ioc_inv_le ha hab) (Nat.cast_nonneg X)

/-- Pointwise bound on `bandInd a b n * bandInd a b (n + 1)` for `1 ≤ a` and `1 ≤ n`. -/
lemma bandInd_mul_bandInd_succ_le_sum {a b : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    bandInd (a : ℝ) (b : ℝ) n * bandInd (a : ℝ) (b : ℝ) (n + 1) ≤
      ∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
          (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) := by
  have hnonneg : 0 ≤ ∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  unfold bandInd
  rw [if_neg (by omega : n ≠ 0), if_neg (by omega : n + 1 ≠ 0)]
  by_cases hn_band : (a : ℝ) < (P n : ℝ) ∧ (P n : ℝ) ≤ (b : ℝ)
  · by_cases hn1_band : (a : ℝ) < (P (n + 1) : ℝ) ∧ (P (n + 1) : ℝ) ≤ (b : ℝ)
    · rw [if_pos hn_band, if_pos hn1_band, mul_one]
      have hq_gt : a < P n := Nat.cast_lt.mp hn_band.1
      have hq_le : P n ≤ b := Nat.cast_le.mp hn_band.2
      have hp_gt : a < P (n + 1) := Nat.cast_lt.mp hn1_band.1
      have hp_le : P (n + 1) ≤ b := Nat.cast_le.mp hn1_band.2
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn_eq : n = 1 := by omega
        subst hn_eq; simp only [P_one] at hq_gt; omega
      have hq_mem : P n ∈ (Finset.Ioc a b).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, prime_P hn2⟩
      have hp_mem : P (n + 1) ∈ (Finset.Ioc a b).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩, prime_P (by omega)⟩
      have hcond : P n ≠ P (n + 1) ∧ P n ∣ n ∧ P (n + 1) ∣ (n + 1) :=
        ⟨P_ne_P_succ hn, P_dvd n, P_dvd (n + 1)⟩
      calc
        (1 : ℝ) = (if P n ≠ P (n + 1) ∧ P n ∣ n ∧ P (n + 1) ∣ (n + 1) then (1 : ℝ) else 0) := by
          rw [if_pos hcond]
        _ ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
              (if P n ≠ p ∧ P n ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun p => if P n ≠ p ∧ P n ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hp_mem
        _ ≤ ∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
              ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
                (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun q => ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
              (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hq_mem
    · rw [if_neg hn1_band, mul_zero]
      exact hnonneg
  · rw [if_neg hn_band, zero_mul]
    exact hnonneg

/-- Lower-quadrant diagonal collision bound: for `2 ≤ a ≤ b`, the number of `n ∈ Ico 1 X`
with both `P n ∈ (a, b]` and `P (n + 1) ∈ (a, b]` is bounded without any sieve by
`X * ((log b - log a + 2 * C_M) / log a)^2 + b^2`. -/
theorem sum_bandInd_mul_bandInd_succ_le (X : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico 1 X, bandInd (a : ℝ) (b : ℝ) n * bandInd (a : ℝ) (b : ℝ) (n + 1) ≤
      (X : ℝ) * ((Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst) / Real.log (a : ℝ)) ^ 2 +
        (b : ℝ) ^ 2 := by
  have ha1 : 1 ≤ a := by omega
  let P_ab := (Finset.Ioc a b).filter Nat.Prime
  have h_step1 : ∑ n ∈ Finset.Ico 1 X, bandInd (a : ℝ) (b : ℝ) n * bandInd (a : ℝ) (b : ℝ) (n + 1) ≤
      ∑ q ∈ P_ab, ∑ p ∈ P_ab,
        ∑ n ∈ Finset.Ico 1 X, (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) := by
    calc
      ∑ n ∈ Finset.Ico 1 X, bandInd (a : ℝ) (b : ℝ) n * bandInd (a : ℝ) (b : ℝ) (n + 1)
        ≤ ∑ n ∈ Finset.Ico 1 X, ∑ q ∈ P_ab, ∑ p ∈ P_ab,
            (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Ico] at hn
          exact bandInd_mul_bandInd_succ_le_sum ha1 hn.1
      _ = ∑ q ∈ P_ab, ∑ n ∈ Finset.Ico 1 X, ∑ p ∈ P_ab,
            (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ q ∈ P_ab, ∑ p ∈ P_ab, ∑ n ∈ Finset.Ico 1 X,
            (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
  have h_step2 : ∑ q ∈ P_ab, ∑ p ∈ P_ab,
        ∑ n ∈ Finset.Ico 1 X, (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) ≤
      ∑ q ∈ P_ab, ∑ p ∈ P_ab, ((X : ℝ) * (((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p : ℝ))) + 1) := by
    refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun p hp => ?_
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    by_cases hqp : q = p
    · subst hqp
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity
    · have hcop : Nat.Coprime q p := (Nat.coprime_primes hq_prime hp_prime).mpr hqp
      have hcard_eq : ∑ n ∈ Finset.Ico 1 X, (if q ≠ p ∧ q ∣ n ∧ p ∣ (n + 1) then (1 : ℝ) else 0) =
          (((Finset.Ico 1 X).filter (fun n => q ∣ n ∧ p ∣ (n + 1))).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h : q ∣ n ∧ p ∣ (n + 1)
        · rw [if_pos ⟨hqp, h⟩, if_pos h]; norm_num
        · rw [if_neg (fun hc => h hc.2), if_neg h]; norm_num
      rw [hcard_eq]
      have h1 : (((Finset.Ico 1 X).filter (fun n => q ∣ n ∧ p ∣ (n + 1))).card : ℝ) ≤
          ((X / (q * p) : ℕ) : ℝ) + 1 := by
        exact_mod_cast card_dvd_dvd_succ_le X hq_prime.pos hp_prime.pos hcop
      have h2 : ((X / (q * p) : ℕ) : ℝ) ≤ (X : ℝ) / ((q * p : ℕ) : ℝ) := Nat.cast_div_le
      have h3 : (X : ℝ) / ((q * p : ℕ) : ℝ) =
          (X : ℝ) * (((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by
        push_cast; ring
      linarith
  have h_sum_split : ∑ q ∈ P_ab, ∑ p ∈ P_ab,
        ((X : ℝ) * (((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p : ℝ))) + 1) =
      (X : ℝ) * (∑ p ∈ P_ab, (1 : ℝ) / (p : ℝ)) ^ 2 + (P_ab.card : ℝ) ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    congr 1
    · congr 1
      rw [sq, Finset.sum_mul]
    · ring
  have h_inv_sq : (∑ p ∈ P_ab, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
      ((Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst) / Real.log (a : ℝ)) ^ 2 := by
    have hnonneg : 0 ≤ ∑ p ∈ P_ab, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun p _ => by positivity
    exact sq_le_sq' (by linarith [sum_prime_Ioc_inv_le ha hab]) (sum_prime_Ioc_inv_le ha hab)
  have h_card_le : (P_ab.card : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by
    have hsub : P_ab ⊆ Finset.Icc 1 b := by
      intro p hp
      have hp_ioc := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_Ioc] at hp_ioc
      rw [Finset.mem_Icc]
      omega
    have hle_b : P_ab.card ≤ b := by
      simpa using Finset.card_le_card hsub
    have hle_R : (P_ab.card : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hle_b
    exact pow_le_pow_left₀ (Nat.cast_nonneg P_ab.card) hle_R 2
  linarith [h_step1, h_step2, h_sum_split,
    mul_le_mul_of_nonneg_left h_inv_sq (Nat.cast_nonneg X), h_card_le]

/-- Single-prime decoupled approximation to `bandInd a b n`:
`∑_{p ∈ (a, b] prime, p ∣ n} smoothInd a (n / p)`. -/
noncomputable def decoupledBandInd (a b : ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
    if p ∣ n then smoothInd (a : ℝ) (n / p) else 0

/-- If `p` is prime, `p ∣ n`, and `smoothInd a (n / p) ≠ 0` with `a < p`, then `P n = p`. -/
lemma P_eq_of_dvd_of_smoothInd_div_ne_zero {a p n : ℕ} (hp : p.Prime) (hap : a < p)
    (hdvd : p ∣ n) (hs : smoothInd (a : ℝ) (n / p) ≠ 0) : P n = p := by
  unfold smoothInd at hs
  split_ifs at hs with hdiv0 hPle
  · exact absurd rfl hs
  · have hP_div : P (n / p) ≤ a := Nat.cast_le.mp hPle
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    have hp0 : p ≠ 0 := hp.ne_zero
    have hPp : P p = p := Nat.Prime.maxPrimeFac_eq_self hp
    rw [← hmul, P_mul hp0 hdiv0, hPp]
    exact max_eq_left (le_of_lt (lt_of_le_of_lt hP_div hap))
  · exact absurd rfl hs

/-- Exact factorization of `decoupledBandInd a b n` for `1 ≤ a`:
only the term `p = P n` can be non-zero in the sum over `p ∈ (a, b]`. -/
theorem decoupledBandInd_eq_mul {a b : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    decoupledBandInd a b n = bandInd (a : ℝ) (b : ℝ) n * smoothInd (a : ℝ) (n / P n) := by
  unfold decoupledBandInd
  by_cases hmem : P n ∈ (Finset.Ioc a b).filter Nat.Prime
  · have hsum : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (if p ∣ n then smoothInd (a : ℝ) (n / p) else 0) =
        if P n ∣ n then smoothInd (a : ℝ) (n / P n) else 0 := by
      refine Finset.sum_eq_single (P n) (fun p hp hne => ?_) (fun hnot => absurd hmem hnot)
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      by_cases hdvd : p ∣ n
      · rw [if_pos hdvd]
        by_contra hs
        exact hne (P_eq_of_dvd_of_smoothInd_div_ne_zero hp.2 hp.1.1 hdvd hs).symm
      · rw [if_neg hdvd]
    rw [hsum, if_pos (P_dvd n)]
    rw [Finset.mem_filter, Finset.mem_Ioc] at hmem
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp only [P_zero] at hmem
      omega
    have hband : bandInd (a : ℝ) (b : ℝ) n = 1 := by
      unfold bandInd
      rw [if_neg hn0, if_pos ⟨Nat.cast_lt.mpr hmem.1.1, Nat.cast_le.mpr hmem.1.2⟩]
    rw [hband, one_mul]
  · have hsum : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (if p ∣ n then smoothInd (a : ℝ) (n / p) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hne : p ≠ P n := fun heq => hmem (heq ▸ hp)
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      by_cases hdvd : p ∣ n
      · rw [if_pos hdvd]
        by_contra hs
        exact hne (P_eq_of_dvd_of_smoothInd_div_ne_zero hp.2 hp.1.1 hdvd hs).symm
      · rw [if_neg hdvd]
    have hband0 : bandInd (a : ℝ) (b : ℝ) n = 0 := by
      unfold bandInd
      split_ifs with hn0 hb
      · rfl
      · exfalso
        have h1 : a < P n := Nat.cast_lt.mp hb.1
        have h2 : P n ≤ b := Nat.cast_le.mp hb.2
        have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n = 1 := by omega
          subst hn1; simp only [P_one] at h1; omega
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, prime_P hn2⟩)
      · rfl
    rw [hsum, hband0, zero_mul]

/-- Pointwise identity `bandInd a b n - decoupledBandInd a b n = bandInd a b n * bandInd a b (n / P n)`. -/
lemma bandInd_sub_decoupledBandInd_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    bandInd (a : ℝ) (b : ℝ) n - decoupledBandInd a b n =
      bandInd (a : ℝ) (b : ℝ) n * bandInd (a : ℝ) (b : ℝ) (n / P n) := by
  rw [decoupledBandInd_eq_mul ha n]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · by_cases h_ab : (a : ℝ) < (P n : ℝ) ∧ (P n : ℝ) ≤ (b : ℝ)
    · have hb1 : bandInd (a : ℝ) (b : ℝ) n = 1 := by
        unfold bandInd
        rw [if_neg hn0, if_pos h_ab]
      have hPn_le_b : P n ≤ b := Nat.cast_le.mp h_ab.2
      have hdiv0 : n / P n ≠ 0 := by
        have hpos : 0 < P n := one_le_P (Nat.pos_of_ne_zero hn0)
        exact ne_of_gt (Nat.div_pos (P_le_self n) hpos)
      have hPdiv_le_b : (P (n / P n) : ℝ) ≤ (b : ℝ) := by
        have hdvd : n / P n ∣ n := Nat.div_dvd_of_dvd (P_dvd n)
        exact Nat.cast_le.mpr ((P_le_of_dvd hn0 hdvd).trans hPn_le_b)
      have hzb : smoothInd (b : ℝ) (n / P n) = 1 := smoothInd_eq_one hdiv0 hPdiv_le_b
      rw [hb1, bandInd_eq_sub (a : ℝ) (b : ℝ) (Nat.cast_le.mpr hab) (n / P n), hzb]
      ring
    · have hb0 : bandInd (a : ℝ) (b : ℝ) n = 0 := by
        unfold bandInd
        rw [if_neg hn0, if_neg h_ab]
      rw [hb0]
      ring

/-- Pointwise upper bound on `|bandInd a b n - decoupledBandInd a b n|` by products of two primes in `(a, b]`. -/
lemma abs_bandInd_sub_decoupledBandInd_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    |bandInd (a : ℝ) (b : ℝ) n - decoupledBandInd a b n| ≤
      ∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
          (if q * p ∣ n then (1 : ℝ) else 0) := by
  rw [bandInd_sub_decoupledBandInd_eq ha hab n,
    abs_of_nonneg (mul_nonneg (bandInd_nonneg _ _ _) (bandInd_nonneg _ _ _))]
  calc
    bandInd (a : ℝ) (b : ℝ) n * bandInd (a : ℝ) (b : ℝ) (n / P n)
      ≤ bandInd (a : ℝ) (b : ℝ) n *
          ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (if p ∣ (n / P n) then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (bandInd_le_sum_prime_Ioc ha (n / P n)) (bandInd_nonneg _ _ _)
    _ ≤ ∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
          ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
            (if q * p ∣ n then (1 : ℝ) else 0) := by
        unfold bandInd
        split_ifs with hn0 hband
        · simp only [zero_mul]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · rw [one_mul]
          have hq_gt : a < P n := Nat.cast_lt.mp hband.1
          have hq_le : P n ≤ b := Nat.cast_le.mp hband.2
          have hn2 : 2 ≤ n := by
            by_contra hlt
            have hn1 : n = 1 := by omega
            subst hn1; simp only [P_one] at hq_gt; omega
          have hq_mem : P n ∈ (Finset.Ioc a b).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, prime_P hn2⟩
          calc
            ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (if p ∣ (n / P n) then (1 : ℝ) else 0)
              ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (if P n * p ∣ n then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun p _ => ?_
                by_cases hp : p ∣ (n / P n)
                · have hmul_dvd : P n * p ∣ n := by
                    conv_rhs => rw [← Nat.mul_div_cancel' (P_dvd n)]
                    exact Nat.mul_dvd_mul_left (P n) hp
                  rw [if_pos hp, if_pos hmul_dvd]
                · rw [if_neg hp]
                  split_ifs <;> norm_num
            _ ≤ ∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
                  ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
                    (if q * p ∣ n then (1 : ℝ) else 0) :=
              Finset.single_le_sum (f := fun q => ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
                  (if q * p ∣ n then (1 : ℝ) else 0))
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hq_mem
        · simp only [zero_mul]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- `L¹` error bound for replacing `bandInd a b` by the single-prime convolution `decoupledBandInd a b`. -/
theorem sum_abs_bandInd_sub_decoupledBandInd_le (X : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico 1 X, |bandInd (a : ℝ) (b : ℝ) n - decoupledBandInd a b n| ≤
      (X : ℝ) * ((Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst) / Real.log (a : ℝ)) ^ 2 := by
  have ha1 : 1 ≤ a := by omega
  let P_ab := (Finset.Ioc a b).filter Nat.Prime
  have h1 : ∑ n ∈ Finset.Ico 1 X, |bandInd (a : ℝ) (b : ℝ) n - decoupledBandInd a b n| ≤
      ∑ q ∈ P_ab, ∑ p ∈ P_ab, ∑ n ∈ Finset.Ico 1 X, (if q * p ∣ n then (1 : ℝ) else 0) := by
    calc
      ∑ n ∈ Finset.Ico 1 X, |bandInd (a : ℝ) (b : ℝ) n - decoupledBandInd a b n|
        ≤ ∑ n ∈ Finset.Ico 1 X, ∑ q ∈ P_ab, ∑ p ∈ P_ab, (if q * p ∣ n then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun n _ => abs_bandInd_sub_decoupledBandInd_le ha1 hab n
      _ = ∑ q ∈ P_ab, ∑ n ∈ Finset.Ico 1 X, ∑ p ∈ P_ab, (if q * p ∣ n then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ q ∈ P_ab, ∑ p ∈ P_ab, ∑ n ∈ Finset.Ico 1 X, (if q * p ∣ n then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 : ∑ q ∈ P_ab, ∑ p ∈ P_ab, ∑ n ∈ Finset.Ico 1 X, (if q * p ∣ n then (1 : ℝ) else 0) ≤
      ∑ q ∈ P_ab, ∑ p ∈ P_ab, (X : ℝ) * (((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by
    refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun p hp => ?_
    have hq_pos : 0 < q := (Finset.mem_filter.mp hq).2.pos
    have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hqp_pos : 0 < q * p := Nat.mul_pos hq_pos hp_pos
    have hcard : ∑ n ∈ Finset.Ico 1 X, (if q * p ∣ n then (1 : ℝ) else 0) =
        (((Finset.Ico 1 X).filter (fun n => q * p ∣ n)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hcard]
    have hc1 : (((Finset.Ico 1 X).filter (fun n => q * p ∣ n)).card : ℝ) ≤
        ((X / (q * p) : ℕ) : ℝ) := by
      exact_mod_cast card_Ico_dvd_le X hqp_pos
    have hc2 : ((X / (q * p) : ℕ) : ℝ) ≤ (X : ℝ) / ((q * p : ℕ) : ℝ) := Nat.cast_div_le
    have hc3 : (X : ℝ) / ((q * p : ℕ) : ℝ) =
        (X : ℝ) * (((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by
      push_cast; ring
    linarith
  have h3 : ∑ q ∈ P_ab, ∑ p ∈ P_ab, (X : ℝ) * (((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p : ℝ))) =
      (X : ℝ) * (∑ p ∈ P_ab, (1 : ℝ) / (p : ℝ)) ^ 2 := by
    simp only [← Finset.mul_sum]
    congr 1
    rw [sq, Finset.sum_mul]
  have h4 : (∑ p ∈ P_ab, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
      ((Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst) / Real.log (a : ℝ)) ^ 2 := by
    have hnonneg : 0 ≤ ∑ p ∈ P_ab, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun p _ => by positivity
    exact sq_le_sq' (by linarith [sum_prime_Ioc_inv_le ha hab]) (sum_prime_Ioc_inv_le ha hab)
  linarith [h1, h2, h3, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg X)]

/-- If `d` is a composite prime power, `d / d.minFac` is a prime power with the same `minFac`. -/
lemma isPrimePow_div_minFac {d : ℕ} (hd : IsPrimePow d) (hnp : ¬d.Prime) :
    IsPrimePow (d / d.minFac) ∧ (d / d.minFac).minFac = d.minFac := by
  rw [isPrimePow_nat_iff] at hd
  rcases hd with ⟨p, k, hp, hk, hpk⟩
  have hmin : d.minFac = p := by
    rw [← hpk]
    exact hp.pow_minFac hk.ne'
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [← hpk, hk1, pow_one] at hnp
    exact hnp hp
  have hdiv : d / d.minFac = p ^ (k - 1) := by
    have hpow : d = p ^ (k - 1) * p := by
      rw [← hpk, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [hmin, hpow, Nat.mul_div_cancel _ hp.pos]
  rw [hdiv]
  have hk1 : k - 1 ≠ 0 := by omega
  refine ⟨?_, (hp.pow_minFac hk1).trans hmin.symm⟩
  rw [isPrimePow_nat_iff]
  exact ⟨p, k - 1, hp, by omega, rfl⟩

/-- Self-bounding prime-power Mertens estimate for all `d ≤ X` with `P d ≤ y`. -/
theorem sum_vonMangoldt_div_le_two_mul_mertensPartialSum (X : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    ∑ d ∈ (Finset.Icc 1 X).filter (fun d => P d ≤ y), Λ d / (d : ℝ) ≤
      2 * mertensPartialSum y := by
  let S := ((Finset.Icc 1 X).filter (fun d => P d ≤ y)).filter IsPrimePow
  have h_eq : ∑ d ∈ (Finset.Icc 1 X).filter (fun d => P d ≤ y), Λ d / (d : ℝ) =
      ∑ d ∈ S, Λ d / (d : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ IsPrimePow]
    have h0 : ∑ d ∈ ((Finset.Icc 1 X).filter (fun d => P d ≤ y)).filter (fun d => ¬IsPrimePow d),
        Λ d / (d : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_filter] at hd
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hd.2, zero_div]
    linarith
  rw [h_eq]
  let S₁ := S.filter (fun d => d ≤ y)
  let S₂ := S.filter (fun d => ¬d ≤ y)
  have h_split : ∑ d ∈ S, Λ d / (d : ℝ) =
      (∑ d ∈ S₁, Λ d / (d : ℝ)) + (∑ d ∈ S₂, Λ d / (d : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun d => d ≤ y) _).symm
  have hS₁ : ∑ d ∈ S₁, Λ d / (d : ℝ) ≤ mertensPartialSum y := by
    unfold mertensPartialSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => ?_)
    · simp only [S₁, S, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨hd.1.1.1.1, hd.2⟩
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  let f : ℕ → ℕ := fun d => d / d.minFac
  have h_np : ∀ d ∈ S₂, ¬d.Prime := by
    intro d hd hp
    simp only [S₂, S, Finset.mem_filter] at hd
    have hPd : P d = d := Nat.Prime.maxPrimeFac_eq_self hp
    omega
  have h_maps : Set.MapsTo f ↑S₂ ↑S := by
    intro d hd
    have hnp := h_np d (Finset.mem_coe.mp hd)
    simp only [Finset.mem_coe, S₂, S, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    have hpp := (isPrimePow_div_minFac hd.1.2 hnp).1
    have hd2 : 2 ≤ d := by omega
    have hmin_pos : 0 < d.minFac := (Nat.minFac_prime (by omega)).pos
    have hdiv_pos : 1 ≤ d / d.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hmin_pos
    have hdiv_le : d / d.minFac ≤ X := (Nat.div_le_self d d.minFac).trans hd.1.1.1.2
    have hP_le : P (d / d.minFac) ≤ y :=
      (P_le_of_dvd (by omega) (Nat.div_dvd_of_dvd (Nat.minFac_dvd d))).trans hd.1.1.2
    exact ⟨⟨⟨hdiv_pos, hdiv_le⟩, hP_le⟩, hpp⟩
  have h_inj : Set.InjOn f ↑S₂ := by
    intro d₁ hd₁ d₂ hd₂ heq
    dsimp [f] at heq
    have hnp₁ := h_np d₁ (Finset.mem_coe.mp hd₁)
    have hnp₂ := h_np d₂ (Finset.mem_coe.mp hd₂)
    simp only [Finset.mem_coe, S₂, S, Finset.mem_filter] at hd₁ hd₂
    have hm₁ := (isPrimePow_div_minFac hd₁.1.2 hnp₁).2
    have hm₂ := (isPrimePow_div_minFac hd₂.1.2 hnp₂).2
    have hmin_eq : d₁.minFac = d₂.minFac := by
      rw [← hm₁, heq, hm₂]
    rw [← Nat.mul_div_cancel' (Nat.minFac_dvd d₁), ← Nat.mul_div_cancel' (Nat.minFac_dvd d₂),
      heq, hmin_eq]
  have hS₂_step : ∑ d ∈ S₂, Λ d / (d : ℝ) ≤ (1 / 2 : ℝ) * ∑ d ∈ S₂, Λ (f d) / (f d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hnp := h_np d hd
    simp only [S₂, S, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases isPrimePow_div_minFac hd.1.2 hnp with ⟨hpp_f, hmin_f⟩
    have hΛ : Λ d = Λ (f d) := by
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos hd.1.2,
        ArithmeticFunction.vonMangoldt_apply, if_pos hpp_f, hmin_f]
    have hd2 : 2 ≤ d := by omega
    have hmin2 : 2 ≤ d.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmul : d = d.minFac * f d := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm
    have hfd_le : 2 * (f d : ℝ) ≤ (d : ℝ) := by
      have : 2 * f d ≤ d := by
        calc 2 * f d ≤ d.minFac * f d := Nat.mul_le_mul_right (f d) hmin2
        _ = d := hmul.symm
      exact_mod_cast this
    have hfd_pos : (0 : ℝ) < (f d : ℝ) := by
      have hmin_pos : 0 < d.minFac := by omega
      have : 0 < f d := Nat.div_pos (Nat.minFac_le (by omega)) hmin_pos
      exact_mod_cast this
    rw [hΛ, show (1 / 2 : ℝ) * (Λ (f d) / (f d : ℝ)) = Λ (f d) / (2 * (f d : ℝ)) by ring]
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) hfd_le
  have hS₂_img : ∑ d ∈ S₂, Λ (f d) / (f d : ℝ) ≤ ∑ m ∈ S, Λ m / (m : ℝ) := by
    rw [← Finset.sum_image (f := fun m => Λ m / (m : ℝ)) h_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr h_maps)
      (fun m _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg m))
  linarith

/-- Pointwise bound on `smoothInd y n * log n` by divisors `d ≤ X` with `P d ≤ y`. -/
lemma smoothInd_mul_log_le_sum_Icc (X y : ℕ) {n : ℕ} (hn : n ∈ Finset.Ico 1 X) :
    smoothInd (y : ℝ) n * Real.log (n : ℝ) ≤
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => P d ≤ y), (if d ∣ n then Λ d else 0) := by
  rw [Finset.mem_Ico] at hn
  rw [smoothInd_mul_log (y : ℝ) n]
  calc
    ∑ d ∈ n.divisors, (if (P d : ℝ) ≤ (y : ℝ) then Λ d * smoothInd (y : ℝ) (n / d) else 0)
      ≤ ∑ d ∈ n.divisors, (if P d ≤ y then Λ d else 0) := by
        refine Finset.sum_le_sum fun d _ => ?_
        by_cases hPd : P d ≤ y
        · have hPdR : (P d : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hPd
          rw [if_pos hPdR, if_pos hPd]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (smoothInd_le_one _ _)
        · have hPdR : ¬(P d : ℝ) ≤ (y : ℝ) := by exact_mod_cast hPd
          rw [if_neg hPdR, if_neg hPd]
    _ = ∑ d ∈ n.divisors.filter (fun d => P d ≤ y), Λ d := by
        rw [Finset.sum_filter]
    _ = ∑ d ∈ n.divisors.filter (fun d => P d ≤ y), (if d ∣ n then Λ d else 0) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_filter] at hd
        rw [if_pos (Nat.dvd_of_mem_divisors hd.1)]
    _ ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d => P d ≤ y), (if d ∣ n then Λ d else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => ?_)
        · simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hn.1
          have hd_le : d ≤ X := (Nat.le_of_dvd hn.1 hd.1.1).trans (le_of_lt hn.2)
          exact ⟨⟨hd_pos, hd_le⟩, hd.2⟩
        · split_ifs
          · exact ArithmeticFunction.vonMangoldt_nonneg
          · norm_num

/-- Hildebrand-Mertens bound on the log-weighted smooth number sum `∑_{n < X} u_y(n) log n`. -/
theorem sum_smoothInd_mul_log_le (X : ℕ) {y : ℕ} (hy : 2 ≤ y) :
    ∑ n ∈ Finset.Ico 1 X, smoothInd (y : ℝ) n * Real.log (n : ℝ) ≤
      2 * (X : ℝ) * (Real.log (y : ℝ) + mertensConst) := by
  let D := (Finset.Icc 1 X).filter (fun d => P d ≤ y)
  have h1 : ∑ n ∈ Finset.Ico 1 X, smoothInd (y : ℝ) n * Real.log (n : ℝ) ≤
      ∑ d ∈ D, ∑ n ∈ Finset.Ico 1 X, (if d ∣ n then Λ d else 0) := by
    calc
      ∑ n ∈ Finset.Ico 1 X, smoothInd (y : ℝ) n * Real.log (n : ℝ)
        ≤ ∑ n ∈ Finset.Ico 1 X, ∑ d ∈ D, (if d ∣ n then Λ d else 0) :=
          Finset.sum_le_sum fun n hn => smoothInd_mul_log_le_sum_Icc X y hn
      _ = ∑ d ∈ D, ∑ n ∈ Finset.Ico 1 X, (if d ∣ n then Λ d else 0) := Finset.sum_comm
  have h2 : ∑ d ∈ D, ∑ n ∈ Finset.Ico 1 X, (if d ∣ n then Λ d else 0) ≤
      (X : ℝ) * ∑ d ∈ D, Λ d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd
    have hcard : ∑ n ∈ Finset.Ico 1 X, (if d ∣ n then Λ d else 0) =
        Λ d * (((Finset.Ico 1 X).filter (fun n => d ∣ n)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hcard]
    have hc1 : (((Finset.Ico 1 X).filter (fun n => d ∣ n)).card : ℝ) ≤ ((X / d : ℕ) : ℝ) := by
      exact_mod_cast card_Ico_dvd_le X (by omega)
    have hc2 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hle : (((Finset.Ico 1 X).filter (fun n => d ∣ n)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) :=
      hc1.trans hc2
    calc
      Λ d * (((Finset.Ico 1 X).filter (fun n => d ∣ n)).card : ℝ)
        ≤ Λ d * ((X : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hle ArithmeticFunction.vonMangoldt_nonneg
      _ = (X : ℝ) * (Λ d / (d : ℝ)) := by ring
  have h3 := sum_vonMangoldt_div_le_two_mul_mertensPartialSum X (by omega : 1 ≤ y)
  have h4 : mertensPartialSum y ≤ Real.log (y : ℝ) + mertensConst := by
    linarith [(abs_le.mp (abs_mertensPartialSum_sub_log_le hy)).2]
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  nlinarith

/-- Hildebrand-Mertens smooth number upper bound with arbitrary cutoff `2 ≤ M`:
`Ψ(X, y) ≤ M + 2 X (log y + C_M) / log M`. -/
theorem sum_smoothInd_le (X : ℕ) {M y : ℕ} (hM : 2 ≤ M) (hy : 2 ≤ y) :
    ∑ n ∈ Finset.Ico 1 X, smoothInd (y : ℝ) n ≤
      (M : ℝ) + 2 * (X : ℝ) * (Real.log (y : ℝ) + mertensConst) / Real.log (M : ℝ) := by
  have hM_gt_one : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hM)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt_one
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 X) (fun n => n < M)]
  have h_small : ∑ n ∈ (Finset.Ico 1 X).filter (fun n => n < M), smoothInd (y : ℝ) n ≤ (M : ℝ) := by
    calc
      ∑ n ∈ (Finset.Ico 1 X).filter (fun n => n < M), smoothInd (y : ℝ) n
        ≤ ∑ n ∈ Finset.range M, (1 : ℝ) := by
          refine (Finset.sum_le_sum fun n _ => smoothInd_le_one (y : ℝ) n).trans ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by norm_num)
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
          exact hn.2
      _ = (M : ℝ) := by simp
  have h_large : ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ¬n < M), smoothInd (y : ℝ) n ≤
      2 * (X : ℝ) * (Real.log (y : ℝ) + mertensConst) / Real.log (M : ℝ) := by
    rw [le_div_iff₀ hlogM_pos, Finset.sum_mul]
    calc
      ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ¬n < M), smoothInd (y : ℝ) n * Real.log (M : ℝ)
        ≤ ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ¬n < M), smoothInd (y : ℝ) n * Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_filter, not_lt] at hn
          refine mul_le_mul_of_nonneg_left ?_ (smoothInd_nonneg _ _)
          exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hn.2)
      _ ≤ ∑ n ∈ Finset.Ico 1 X, smoothInd (y : ℝ) n * Real.log (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
          rw [Finset.mem_Ico] at hn
          exact mul_nonneg (smoothInd_nonneg _ _) (Real.log_nonneg (by exact_mod_cast hn.1))
      _ ≤ 2 * (X : ℝ) * (Real.log (y : ℝ) + mertensConst) := sum_smoothInd_mul_log_le X hy
  linarith

end Erdos371
