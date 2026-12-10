import FormalConjecturesUtil
import Submission.MiddleDivisors

/-!
# Divisor sums under a linear bound

If `g n ≤ K * (n + 1)`, complementation sends each divisor of `g n` larger
than `n` injectively into `Finset.Iic K`. Thus omitting these divisors changes
each summand by at most `K + 1`, and changes the partial sum by at most
`(K + 1) * (N + 1)`. This error vanishes after normalization by `N log N`.
Neither the bound nor the resulting limit equivalence needs `g n > 0`.
-/

open Filter
open scoped Topology

namespace Erdos975

/-- Complementation bounds the number of divisors above `n`. This includes
`n = 0` and `m = 0`, since the divisor finset of zero is empty. -/
lemma card_large_divisors_le_of_linear_bound (m n K : ℕ)
    (hm : m ≤ K * (n + 1)) :
    (m.divisors.filter (fun d ↦ n < d)).card ≤ K + 1 := by
  rw [← Nat.card_Iic K]
  apply Finset.card_le_card_of_injOn (fun d ↦ m / d)
  · intro d hd
    have hnd : n + 1 ≤ d := Nat.succ_le_of_lt (Finset.mem_filter.mp hd).2
    apply Finset.mem_Iic.mpr
    apply Nat.div_le_of_le_mul
    calc
      m ≤ K * (n + 1) := hm
      _ ≤ K * d := Nat.mul_le_mul_left K hnd
      _ = d * K := Nat.mul_comm K d
  · intro d hd e he hde
    have hd' := (Finset.mem_filter.mp hd).1
    have he' := (Finset.mem_filter.mp he).1
    calc
      d = m / (m / d) := (divisor_complement_involutive hd').symm
      _ = m / (m / e) := congrArg (fun x ↦ m / x) hde
      _ = e := divisor_complement_involutive he'

/-- The error from keeping only the divisors at most `n` is nonnegative and
uniformly bounded whenever `m ≤ K * (n + 1)`. -/
lemma sigma_zero_sub_small_bounds_of_linear_bound (m n K : ℕ)
    (hm : m ≤ K * (n + 1)) :
    0 ≤ (ArithmeticFunction.sigma 0 m : ℝ) -
      ((m.divisors.filter (fun d ↦ d ≤ n)).card : ℝ) ∧
    (ArithmeticFunction.sigma 0 m : ℝ) -
      ((m.divisors.filter (fun d ↦ d ≤ n)).card : ℝ) ≤ (K : ℝ) + 1 := by
  have hcard : (m.divisors.filter (fun d ↦ d ≤ n)).card +
      (m.divisors.filter (fun d ↦ n < d)).card = ArithmeticFunction.sigma 0 m := by
    simpa only [not_le, ArithmeticFunction.sigma_zero_apply] using
      (Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d ↦ d ≤ n))
  have hcard' : ((m.divisors.filter (fun d ↦ d ≤ n)).card : ℝ) +
      ((m.divisors.filter (fun d ↦ n < d)).card : ℝ) =
        (ArithmeticFunction.sigma 0 m : ℝ) := by
    exact_mod_cast hcard
  have hlarge : ((m.divisors.filter (fun d ↦ n < d)).card : ℝ) ≤ (K : ℝ) + 1 := by
    exact_mod_cast card_large_divisors_le_of_linear_bound m n K hm
  constructor
  · have hnonneg := Nat.cast_nonneg (α := ℝ)
      (m.divisors.filter (fun d ↦ n < d)).card
    linarith
  · linarith

/-- A uniformly bounded nonnegative summand has negligible inclusive partial
sums after normalization by `N log N`. The bound `C` is real-valued. -/
lemma normalized_bounded_sum_tendsto_zero (a : ℕ → ℝ) (C : ℝ)
    (h_nonneg : ∀ n, 0 ≤ a n) (h_bound : ∀ n, a n ≤ C) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ≤ N, a n) / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmajorant : Tendsto
      (fun N : ℕ ↦ C * ((N : ℝ) + 1) / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
    have h₁ : Tendsto (fun N : ℕ ↦ C / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have h₂ : Tendsto
        (fun N : ℕ ↦ C / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop nat_mul_log_tendsto_atTop
    have hsum := h₁.add h₂
    simp only [add_zero] at hsum
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hN0 : (N : ℝ) ≠ 0 := (lt_trans zero_lt_one hN1).ne'
    have hl0 : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
    field_simp [hN0, hl0]
  have hden : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) * Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    apply mul_nonneg (Nat.cast_nonneg _)
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ N by omega)
  apply squeeze_zero' ?_ ?_ hmajorant
  · filter_upwards [hden] with N hN
    exact div_nonneg (Finset.sum_nonneg (fun n _ ↦ h_nonneg n)) hN
  · filter_upwards [hden] with N hN
    apply div_le_div_of_nonneg_right ?_ hN
    calc
      (∑ n ≤ N, a n) ≤ ∑ _n ≤ N, C := Finset.sum_le_sum (fun n _ ↦ h_bound n)
      _ = C * ((N : ℝ) + 1) := by simp [Nat.card_Iic, nsmul_eq_mul, mul_comm]

/-- The normalized difference of total and intrinsic small-divisor partial
sums tends to zero for any natural-valued function bounded by `K * (n + 1)`. -/
theorem sigma_zero_sub_small_Iic_normalized_tendsto_zero
    (g : ℕ → ℕ) (K : ℕ) (h : ∀ n, g n ≤ K * (n + 1)) :
    Tendsto
      (fun N : ℕ ↦
        ((∑ n ≤ N, (ArithmeticFunction.sigma 0 (g n) : ℝ)) -
          (∑ n ≤ N, (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ))) /
            ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  have hlim := normalized_bounded_sum_tendsto_zero
    (fun n ↦ (ArithmeticFunction.sigma 0 (g n) : ℝ) -
      (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ))
    ((K : ℝ) + 1)
    (fun n ↦ (sigma_zero_sub_small_bounds_of_linear_bound (g n) n K (h n)).1)
    (fun n ↦ (sigma_zero_sub_small_bounds_of_linear_bound (g n) n K (h n)).2)
  simpa only [Finset.sum_sub_distrib] using hlim

/-- Under a uniform linear bound, the normalized total divisor sum has limit
`c` if and only if the normalized intrinsic small-divisor sum has limit `c`. -/
theorem tendsto_sigma_zero_Iic_normalized_iff_of_linear_bound
    (g : ℕ → ℕ) (K : ℕ) (h : ∀ n, g n ≤ K * (n + 1)) (c : ℝ) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ≤ N, (ArithmeticFunction.sigma 0 (g n) : ℝ)) /
        ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 c) ↔
    Tendsto
      (fun N : ℕ ↦
        (∑ n ≤ N, (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)) /
          ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 c) := by
  have hdiff := sigma_zero_sub_small_Iic_normalized_tendsto_zero g K h
  constructor
  · intro htotal
    have hlim := htotal.sub hdiff
    simp only [sub_zero] at hlim
    apply hlim.congr'
    exact Eventually.of_forall fun N ↦ by dsimp; ring
  · intro hsmall
    have hlim := hsmall.add hdiff
    simp only [add_zero] at hlim
    apply hlim.congr'
    exact Eventually.of_forall fun N ↦ by dsimp; ring

end Erdos975
