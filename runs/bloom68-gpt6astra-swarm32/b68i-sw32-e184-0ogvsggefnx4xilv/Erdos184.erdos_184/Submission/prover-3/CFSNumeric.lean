import FormalConjecturesUtil

/-!
# Scalar bounds for the CFS robust-reservoir approximation

For natural numbers `4 ≤ m` and `n ≤ m^9`, the explicit parameters below satisfy
all the layering, sampling, and routing numerical inequalities. The exponential
estimate uses the fourth Taylor term of `Real.exp`; it has no analytic premise.

This is a scalar package only, not a graph theorem or a full Erdős–Gallai claim.
No root-of-order or real-power rounding is used.
-/

namespace CFS.Numeric

/-- Expansion threshold. -/
def s (m : ℕ) : ℕ := 8 * m ^ 8
/-- Predecessor threshold. -/
def q (m : ℕ) : ℕ := 16 * m ^ 7
/-- Layer-length parameter. -/
def L (m : ℕ) : ℕ := m ^ 2
/-- Reservoir degree threshold. -/
def R (m : ℕ) : ℕ := 4 * m ^ 6
/-- Local deletion threshold. -/
def τ (m : ℕ) : ℕ := m ^ 6
/-- Number of vertices allowed to have large deletion degree. -/
def H (m : ℕ) : ℕ := 4 * m ^ 5
/-- Sampling probability. -/
noncomputable def p (m : ℕ) : ℝ := (m : ℝ)⁻¹

variable {m n : ℕ}

theorem q_pos (hm : 4 ≤ m) : 0 < q m := by
  have hm0 : 0 < m := by omega
  unfold q
  positivity

theorem four_mul_n_mul_q_le_s_sq (hn : n ≤ m ^ 9) :
    4 * n * q m ≤ s m * s m := by
  unfold q s
  calc
    4 * n * (16 * m ^ 7) ≤ 4 * m ^ 9 * (16 * m ^ 7) := by gcongr
    _ = (8 * m ^ 8) * (8 * m ^ 8) := by ring

theorem n_le_q_mul_L (hn : n ≤ m ^ 9) : n ≤ q m * L m := by
  calc
    n ≤ m ^ 9 := hn
    _ ≤ 16 * m ^ 9 := by omega
    _ = q m * L m := by unfold q L; ring

theorem two_mul_q_le_s (hm : 4 ≤ m) : 2 * q m ≤ s m := by
  unfold q s
  calc
    2 * (16 * m ^ 7) = (8 * m ^ 7) * 4 := by ring
    _ ≤ (8 * m ^ 7) * m := Nat.mul_le_mul_left _ hm
    _ = 8 * m ^ 8 := by ring

theorem p_nonneg (m : ℕ) : 0 ≤ p m := by
  unfold p
  positivity

theorem p_le_one (hm : 4 ≤ m) : p m ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  exact inv_le_one_of_one_le₀ hm1

theorem p_pos (hm : 4 ≤ m) : 0 < p m := by
  have hm0 : 0 < m := by omega
  unfold p
  positivity

theorem p_mul_n_pos (hm : 4 ≤ m) (hnpos : 0 < n) : 0 < p m * (n : ℝ) := by
  exact mul_pos (p_pos hm) (by exact_mod_cast hnpos)

/-- Exact cancellation of the sampling probability against the threshold. -/
theorem p_mul_q (hm : 4 ≤ m) : p m * (q m : ℝ) = 16 * (m : ℝ) ^ 6 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold p q
  push_cast
  field_simp

theorem two_mul_R_le_p_mul_q (hm : 4 ≤ m) :
    2 * (R m : ℝ) ≤ p m * (q m : ℝ) := by
  rw [p_mul_q hm]
  simp only [R, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  nlinarith [show 0 ≤ (m : ℝ) ^ 6 by positivity]

theorem p_mul_q_div_eight (hm : 4 ≤ m) :
    p m * (q m : ℝ) / 8 = 2 * (m : ℝ) ^ 6 := by
  rw [p_mul_q hm]
  ring

/-- The number of events in the union bound is at most `2 m^18`. -/
theorem sq_add_le_two_mul_pow_eighteen (hm : 4 ≤ m) (hn : n ≤ m ^ 9) :
    (n : ℝ) ^ 2 + n ≤ 2 * (m : ℝ) ^ 18 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hnR : (n : ℝ) ≤ (m : ℝ) ^ 9 := by exact_mod_cast hn
  have hpow : (m : ℝ) ^ 9 ≤ (m : ℝ) ^ 18 :=
    pow_le_pow_right₀ hm1 (by norm_num)
  have hsq : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 18 := by
    calc
      (n : ℝ) ^ 2 ≤ ((m : ℝ) ^ 9) ^ 2 := by gcongr
      _ = (m : ℝ) ^ 18 := by ring
  linarith

/-- A strict elementary exponential bound, obtained from the fourth Taylor term. -/
theorem eight_mul_pow_eighteen_lt_exp (hm : 4 ≤ m) :
    8 * (m : ℝ) ^ 18 < Real.exp (2 * (m : ℝ) ^ 6) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hm6 : (12 : ℝ) < (m : ℝ) ^ 6 := by
    have hsq : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 6 :=
      pow_le_pow_right₀ hm1 (by norm_num)
    linarith
  calc
    8 * (m : ℝ) ^ 18 < (2 * (m : ℝ) ^ 6) ^ 4 / (4 : ℕ).factorial := by
      norm_num only [Nat.factorial, Nat.cast_ofNat]
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
      have h := mul_lt_mul_of_pos_right hm6 (show 0 < (m : ℝ) ^ 18 by positivity)
      nlinarith
    _ ≤ Real.exp (2 * (m : ℝ) ^ 6) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 4

/-- The complete scalar union bound, including the case `n = 0`. -/
theorem failure_probability_lt_quarter (hm : 4 ≤ m) (hn : n ≤ m ^ 9) :
    ((n : ℝ) ^ 2 + n) * Real.exp (-(p m * (q m : ℝ)) / 8) < (1 : ℝ) / 4 := by
  have hnum := sq_add_le_two_mul_pow_eighteen hm hn
  have hexp := eight_mul_pow_eighteen_lt_exp hm
  rw [neg_div, p_mul_q_div_eight hm, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  linarith

theorem n_mul_length_le (hm : 4 ≤ m) (hn : n ≤ m ^ 9) :
    n * (L m + 2) ≤ 2 * m ^ 11 := by
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m ^ 2 := by
    have h := le_self_pow₀ hm1 (by norm_num : (2 : ℕ) ≠ 0)
    omega
  have hL : L m + 2 ≤ 2 * m ^ 2 := by unfold L; omega
  calc
    n * (L m + 2) ≤ m ^ 9 * (2 * m ^ 2) := Nat.mul_le_mul hn hL
    _ = 2 * m ^ 11 := by ring

theorem two_mul_usage_le_tau_mul_H (hm : 4 ≤ m) (hn : n ≤ m ^ 9) :
    2 * (n * (L m + 2)) ≤ τ m * H m := by
  calc
    2 * (n * (L m + 2)) ≤ 2 * (2 * m ^ 11) :=
      Nat.mul_le_mul_left 2 (n_mul_length_le hm hn)
    _ = τ m * H m := by unfold τ H; ring

theorem tau_pos (hm : 4 ≤ m) : 0 < τ m := by
  have hm0 : 0 < m := by omega
  unfold τ
  positivity

theorem reservoir_margin (hm : 4 ≤ m) : 4 + H m + τ m < R m := by
  have hm1 : 1 ≤ m := by omega
  have hτ : 0 < τ m := tau_pos hm
  have h4 : 4 ≤ τ m := hm.trans (le_self_pow₀ hm1 (by norm_num : (6 : ℕ) ≠ 0))
  have hH : H m ≤ τ m := by
    unfold H τ
    calc
      4 * m ^ 5 ≤ m * m ^ 5 := Nat.mul_le_mul_right _ hm
      _ = m ^ 6 := by ring
  change 4 + H m + τ m < 4 * τ m
  omega

/-- All scalar requirements, with positivity of `p*n` conditional only on `0 < n`. -/
def ScalarBounds (m n : ℕ) : Prop :=
  0 < q m ∧
  4 * n * q m ≤ s m * s m ∧
  n ≤ q m * L m ∧
  2 * q m ≤ s m ∧
  (0 ≤ p m ∧ p m ≤ 1) ∧
  (0 < n → 0 < p m * (n : ℝ)) ∧
  2 * (R m : ℝ) ≤ p m * (q m : ℝ) ∧
  p m * (q m : ℝ) / 8 = 2 * (m : ℝ) ^ 6 ∧
  ((n : ℝ) ^ 2 + n) * Real.exp (-(p m * (q m : ℝ)) / 8) < (1 : ℝ) / 4 ∧
  n * (L m + 2) ≤ 2 * m ^ 11 ∧
  2 * (n * (L m + 2)) ≤ τ m * H m ∧
  4 + H m + τ m < R m ∧
  0 < τ m

/-- The explicit parameters meet every scalar requirement. -/
theorem scalar_bounds (hm : 4 ≤ m) (hn : n ≤ m ^ 9) : ScalarBounds m n :=
  ⟨q_pos hm, four_mul_n_mul_q_le_s_sq hn, n_le_q_mul_L hn, two_mul_q_le_s hm,
    ⟨p_nonneg m, p_le_one hm⟩, p_mul_n_pos hm, two_mul_R_le_p_mul_q hm,
    p_mul_q_div_eight hm, failure_probability_lt_quarter hm hn, n_mul_length_le hm hn,
    two_mul_usage_le_tau_mul_H hm hn, reservoir_margin hm, tau_pos hm⟩

end CFS.Numeric
