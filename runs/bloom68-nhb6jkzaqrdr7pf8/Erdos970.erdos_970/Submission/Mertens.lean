import FormalConjecturesUtil
import Submission.Buchstab

/-!
# Mertens' First Estimate for Erdős Problem 970

Adapted from `LeanPool.Erdos1196.PreliminariesMertens` (Math Inc., Apache 2.0).
This module proves the bounded-error Mertens estimate
`|∑_{1 ≤ q ≤ t} Λ(q) / q - log t| ≤ log 4 + 5` for all `t ≥ 2`.
-/

namespace Erdos970

open scoped ArithmeticFunction BigOperators

/-- Partial sums of `Λ(q) / q` for `1 ≤ q ≤ t`. -/
noncomputable def mertensPartialSum (t : ℕ) : ℝ :=
  (Finset.Icc 1 t).sum fun q => Λ q / (q : ℝ)

/-- The fractional-part correction in the standard factorial proof of Mertens' estimate. -/
private noncomputable def mertensFractionalError (t : ℕ) : ℝ :=
  (1 / t) * ∑ m ∈ Finset.Icc 1 t, Λ m * ((t : ℝ) / m - ((t / m : ℕ) : ℝ))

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

private lemma mertensFractionalError_nonneg {t : ℕ} (ht : 1 ≤ t) :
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

/-- Bounded-error form of Mertens' first estimate:
`|∑_{1 ≤ q ≤ t} Λ(q) / q - log t| ≤ log 4 + 5` for all `t ≥ 2`. -/
theorem abs_mertensPartialSum_sub_log_le {t : ℕ} (ht : 2 ≤ t) :
    |mertensPartialSum t - Real.log (t : ℝ)| ≤ Real.log 4 + 5 := by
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

theorem mertensEstimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃t : ℕ⦄, 2 ≤ t →
        |mertensPartialSum t - Real.log (t : ℝ)| ≤ C :=
  ⟨Real.log 4 + 5, by positivity, fun _ ht => abs_mertensPartialSum_sub_log_le ht⟩

/-- Exponential upper bound on `oddEulerProd z`:
`oddEulerProd z ≤ exp (- ∑_{p ∈ oddPrimesUpTo z} 1 / p)`. -/
theorem oddEulerProd_le_exp_neg_sum (z : ℕ) :
    oddEulerProd z ≤ Real.exp (- ∑ p ∈ oddPrimesUpTo z, (1 / (p : ℝ))) := by
  unfold oddEulerProd
  have hrew : - ∑ p ∈ oddPrimesUpTo z, (1 / (p : ℝ)) =
      ∑ p ∈ oddPrimesUpTo z, (- (1 / (p : ℝ))) := by
    rw [Finset.sum_neg_distrib]
  rw [hrew, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have hp2 : 2 < p := (mem_oddPrimesUpTo.mp hp).1
    have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · intro p _
    have h := Real.add_one_le_exp (- (1 / (p : ℝ)))
    linarith

/-- Exponential lower bound on `oddEulerProd z`:
`exp (- ∑_{p ∈ oddPrimesUpTo z} 1 / (p - 1)) ≤ oddEulerProd z`. -/
theorem exp_neg_sum_le_oddEulerProd (z : ℕ) :
    Real.exp (- ∑ p ∈ oddPrimesUpTo z, (1 / ((p : ℝ) - 1))) ≤ oddEulerProd z := by
  unfold oddEulerProd
  have hrew : - ∑ p ∈ oddPrimesUpTo z, (1 / ((p : ℝ) - 1)) =
      ∑ p ∈ oddPrimesUpTo z, (- (1 / ((p : ℝ) - 1))) := by
    rw [Finset.sum_neg_distrib]
  rw [hrew, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p _
    exact le_of_lt (Real.exp_pos _)
  · intro p hp
    have hp2 : 2 < p := (mem_oddPrimesUpTo.mp hp).1
    have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hexp := Real.add_one_le_exp (1 / ((p : ℝ) - 1))
    have hident : (1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ)) = 1 := by
      field_simp
      ring
    have hexp_mul : Real.exp (- (1 / ((p : ℝ) - 1))) * Real.exp (1 / ((p : ℝ) - 1)) = 1 := by
      rw [← Real.exp_add]
      simp
    have h1 : Real.exp (- (1 / ((p : ℝ) - 1))) * (1 / ((p : ℝ) - 1) + 1) ≤ 1 := by
      calc Real.exp (- (1 / ((p : ℝ) - 1))) * (1 / ((p : ℝ) - 1) + 1)
          ≤ Real.exp (- (1 / ((p : ℝ) - 1))) * Real.exp (1 / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos _))
        _ = 1 := hexp_mul
    have hsub_pos : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_iff₀ hp_pos]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hsub_pos)
    calc Real.exp (- (1 / ((p : ℝ) - 1)))
        = Real.exp (- (1 / ((p : ℝ) - 1))) * ((1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ))) := by
          rw [hident, mul_one]
      _ = (Real.exp (- (1 / ((p : ℝ) - 1))) * (1 / ((p : ℝ) - 1) + 1)) * (1 - 1 / (p : ℝ)) := by
          ring
      _ ≤ 1 * (1 - 1 / (p : ℝ)) := h2
      _ = 1 - 1 / (p : ℝ) := one_mul _

/-- Disjoint union decomposition `oddPrimesUpTo b = oddPrimesUpTo a ∪ oddPrimesIn a b` for `2 ≤ a ≤ b`. -/
lemma oddPrimesUpTo_union_oddPrimesIn {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    oddPrimesUpTo b = oddPrimesUpTo a ∪ oddPrimesIn a b := by
  ext p
  simp only [Finset.mem_union, mem_oddPrimesUpTo, mem_oddPrimesIn]
  constructor
  · rintro ⟨h2, hpb, hp⟩
    by_cases hpa : p ≤ a
    · exact Or.inl ⟨h2, hpa, hp⟩
    · exact Or.inr ⟨by omega, hpb, hp, by omega⟩
  · rintro (⟨h2, hpa, hp⟩ | ⟨hap, hpb, hp, _⟩)
    · exact ⟨h2, le_trans hpa hle, hp⟩
    · exact ⟨by omega, hpb, hp⟩

lemma disjoint_oddPrimesUpTo_oddPrimesIn (a b : ℕ) :
    Disjoint (oddPrimesUpTo a) (oddPrimesIn a b) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_oddPrimesUpTo] at hp1
  rw [mem_oddPrimesIn] at hp2
  omega

/-- Multiplicative splitting `oddEulerProd b = oddEulerProd a * ∏_{p ∈ oddPrimesIn a b} (1 - 1 / p)`. -/
theorem oddEulerProd_eq_mul_prod_oddPrimesIn {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    oddEulerProd b = oddEulerProd a * ∏ p ∈ oddPrimesIn a b, (1 - 1 / (p : ℝ)) := by
  unfold oddEulerProd
  rw [oddPrimesUpTo_union_oddPrimesIn ha hle,
    Finset.prod_union (disjoint_oddPrimesUpTo_oddPrimesIn a b)]

/-- Exponential lower bound on the Euler product ratio `oddEulerProd b / oddEulerProd a`. -/
theorem exp_neg_sum_le_oddEulerProd_div {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    Real.exp (- ∑ p ∈ oddPrimesIn a b, (1 / ((p : ℝ) - 1))) ≤
      oddEulerProd b / oddEulerProd a := by
  have ha_pos : 0 < oddEulerProd a := oddEulerProd_pos a
  rw [oddEulerProd_eq_mul_prod_oddPrimesIn ha hle, mul_div_cancel_left₀ _ (ne_of_gt ha_pos)]
  have hrew : - ∑ p ∈ oddPrimesIn a b, (1 / ((p : ℝ) - 1)) =
      ∑ p ∈ oddPrimesIn a b, (- (1 / ((p : ℝ) - 1))) := by
    rw [Finset.sum_neg_distrib]
  rw [hrew, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p _
    exact le_of_lt (Real.exp_pos _)
  · intro p hp
    have hp_gt : a < p := (mem_oddPrimesIn.mp hp).1
    have hp2 : 2 < p := by omega
    have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hexp := Real.add_one_le_exp (1 / ((p : ℝ) - 1))
    have hident : (1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ)) = 1 := by
      field_simp; ring
    have hexp_mul : Real.exp (- (1 / ((p : ℝ) - 1))) * Real.exp (1 / ((p : ℝ) - 1)) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : Real.exp (- (1 / ((p : ℝ) - 1))) * (1 / ((p : ℝ) - 1) + 1) ≤ 1 := by
      calc Real.exp (- (1 / ((p : ℝ) - 1))) * (1 / ((p : ℝ) - 1) + 1)
          ≤ Real.exp (- (1 / ((p : ℝ) - 1))) * Real.exp (1 / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos _))
        _ = 1 := hexp_mul
    have hsub_pos : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_iff₀ hp_pos]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hsub_pos)
    calc Real.exp (- (1 / ((p : ℝ) - 1)))
        = Real.exp (- (1 / ((p : ℝ) - 1))) * ((1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ))) := by
          rw [hident, mul_one]
      _ = (Real.exp (- (1 / ((p : ℝ) - 1))) * (1 / ((p : ℝ) - 1) + 1)) * (1 - 1 / (p : ℝ)) := by
          ring
      _ ≤ 1 * (1 - 1 / (p : ℝ)) := h2
      _ = 1 - 1 / (p : ℝ) := one_mul _

/-- Exponential upper bound on the Euler product ratio `oddEulerProd b / oddEulerProd a`. -/
theorem oddEulerProd_div_le_exp_neg_sum {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    oddEulerProd b / oddEulerProd a ≤ Real.exp (- ∑ p ∈ oddPrimesIn a b, (1 / (p : ℝ))) := by
  have ha_pos : 0 < oddEulerProd a := oddEulerProd_pos a
  rw [oddEulerProd_eq_mul_prod_oddPrimesIn ha hle, mul_div_cancel_left₀ _ (ne_of_gt ha_pos)]
  have hrew : - ∑ p ∈ oddPrimesIn a b, (1 / (p : ℝ)) =
      ∑ p ∈ oddPrimesIn a b, (- (1 / (p : ℝ))) := by
    rw [Finset.sum_neg_distrib]
  rw [hrew, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have hp_gt : a < p := (mem_oddPrimesIn.mp hp).1
    have hp2 : 2 < p := by omega
    have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · intro p _
    have h := Real.add_one_le_exp (- (1 / (p : ℝ)))
    linarith

/-- Unconditional upper bound on the prime reciprocal sum over `oddPrimesIn a b`:
`∑_{p ∈ oddPrimesIn a b} 1 / p ≤ log (oddEulerProd a / oddEulerProd b)` for all `2 ≤ a ≤ b`. -/
theorem sum_inv_oddPrimesIn_le_log_div {a b : ℕ} (ha : 2 ≤ a) (hle : a ≤ b) :
    ∑ p ∈ oddPrimesIn a b, (1 / (p : ℝ)) ≤
      Real.log (oddEulerProd a / oddEulerProd b) := by
  have ha_pos : 0 < oddEulerProd a := oddEulerProd_pos a
  have hb_pos : 0 < oddEulerProd b := oddEulerProd_pos b
  have hdiv_pos : 0 < oddEulerProd b / oddEulerProd a := div_pos hb_pos ha_pos
  have hexp := oddEulerProd_div_le_exp_neg_sum ha hle
  have hlog := Real.log_le_log hdiv_pos hexp
  rw [Real.log_exp] at hlog
  have hlog_inv : Real.log (oddEulerProd a / oddEulerProd b) =
      - Real.log (oddEulerProd b / oddEulerProd a) := by
    rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos),
      Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos)]
    ring
  linarith

lemma oddPrimesIn_union {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    oddPrimesIn a c = oddPrimesIn a b ∪ oddPrimesIn b c := by
  ext p
  simp only [Finset.mem_union, mem_oddPrimesIn]
  constructor
  · rintro ⟨hap, hpc, hp, h2⟩
    by_cases hpb : p ≤ b
    · exact Or.inl ⟨hap, hpb, hp, h2⟩
    · exact Or.inr ⟨by omega, hpc, hp, h2⟩
  · rintro (⟨hap, hpb, hp, h2⟩ | ⟨hbp, hpc, hp, h2⟩)
    · exact ⟨hap, le_trans hpb hbc, hp, h2⟩
    · exact ⟨lt_of_le_of_lt hab hbp, hpc, hp, h2⟩

lemma disjoint_oddPrimesIn (a b c : ℕ) :
    Disjoint (oddPrimesIn a b) (oddPrimesIn b c) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_oddPrimesIn] at hp1 hp2
  omega

end Erdos970
