import FormalConjecturesUtil

/-!
# Scalar calibration for the CFS order approximation

This file contains only numerical estimates. In particular, it does not assume
or prove a graph approximation or the Erdős–Gallai decomposition theorem.

The integer parameter is `max 4 (ceil (n^(1/9)))`. The cut and pool terms have
exponent `17/9`, and the positive gap `19/10 - 17/9 = 1/90` absorbs their fixed
coefficients and the discrete binary logarithm. All cutoffs are obtained from
proved Mathlib asymptotics, not from an assumed asymptotic estimate.
-/

namespace CFSOrderNumerics

open Filter Asymptotics

/-- The integer parameter used by the CFS construction, including at order zero. -/
noncomputable def m (n : ℕ) : ℕ := max 4 (Nat.ceil ((n : ℝ) ^ (1 / 9 : ℝ)))

/-- The router's lower bound on the integer parameter holds for every order. -/
theorem four_le_m (n : ℕ) : 4 ≤ m n := le_max_left _ _

theorem m_pos (n : ℕ) : 0 < m n := lt_of_lt_of_le (by norm_num) (four_le_m n)

theorem m_cast_pos (n : ℕ) : 0 < (m n : ℝ) := by exact_mod_cast m_pos n

/-- The ceiling never rounds the real ninth root down. -/
theorem rpow_one_ninth_le_m (n : ℕ) : (n : ℝ) ^ (1 / 9 : ℝ) ≤ (m n : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 (Nat.ceil ((n : ℝ) ^ (1 / 9 : ℝ)))))

/-- The ninth power identity is valid also for `n = 0`. -/
theorem rpow_one_ninth_pow_nine (n : ℕ) : ((n : ℝ) ^ (1 / 9 : ℝ)) ^ 9 = n := by
  simpa only [one_div, Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide : (9 : ℕ) ≠ 0)

/-- The discrete parameter condition needed by the graph construction. -/
theorem le_m_pow_nine (n : ℕ) : n ≤ (m n) ^ 9 := by
  have h : (n : ℝ) ≤ (m n : ℝ) ^ 9 := by
    calc
      (n : ℝ) = ((n : ℝ) ^ (1 / 9 : ℝ)) ^ 9 := (rpow_one_ninth_pow_nine n).symm
      _ ≤ (m n : ℝ) ^ 9 := by gcongr; exact rpow_one_ninth_le_m n
  exact_mod_cast h

/-- The choice is the least admissible integer parameter. -/
theorem m_le_iff {n k : ℕ} : m n ≤ k ↔ 4 ≤ k ∧ n ≤ k ^ 9 := by
  constructor
  · intro h
    exact ⟨(four_le_m n).trans h, (le_m_pow_nine n).trans (Nat.pow_le_pow_left h 9)⟩
  · rintro ⟨hk, hn⟩
    apply max_le hk
    apply Nat.ceil_le.mpr
    calc
      (n : ℝ) ^ (1 / 9 : ℝ) ≤ ((k : ℝ) ^ 9) ^ (1 / 9 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num)
      _ = k := by
        simpa only [one_div, Nat.cast_ofNat] using
          Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (by decide : (9 : ℕ) ≠ 0)

/-- Exact behavior at every perfect ninth power, including zero and one. -/
@[simp] theorem m_pow_nine (k : ℕ) : m (k ^ 9) = max 4 k := by
  have hroot : ((k ^ 9 : ℕ) : ℝ) ^ (1 / 9 : ℝ) = k := by
    rw [Nat.cast_pow]
    simpa only [one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (by decide : (9 : ℕ) ≠ 0)
  unfold m
  rw [hroot]
  simp

/-- Just above a perfect ninth power, the ceiling increases by exactly one. -/
theorem m_pow_nine_add_one (k : ℕ) (hk : 4 ≤ k) : m (k ^ 9 + 1) = k + 1 := by
  apply le_antisymm
  · apply m_le_iff.mpr
    refine ⟨by omega, ?_⟩
    have hpow : k ^ 9 < (k + 1) ^ 9 := by gcongr; omega
    exact Nat.succ_le_of_lt hpow
  · by_contra! h
    have hle : m (k ^ 9 + 1) ≤ k := by omega
    have hbad := (m_le_iff.mp hle).2
    omega

@[simp] theorem m_zero : m 0 = 4 := by
  simpa using m_pow_nine 0

@[simp] theorem m_one : m 1 = 4 := by
  simpa using m_pow_nine 1

/-- Above a fixed, modest threshold, rounding costs at most a factor of two. -/
theorem m_le_two_rpow {n : ℕ} (hn : 4 ^ 9 ≤ n) :
    (m n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 9 : ℝ) := by
  have hroot : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 9 : ℝ) := by
    calc
      (4 : ℝ) = ((4 : ℝ) ^ 9) ^ (1 / 9 : ℝ) := by
        symm
        simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 4)
          (by decide : (9 : ℕ) ≠ 0)
      _ ≤ (n : ℝ) ^ (1 / 9 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 9 : ℝ))
  simp only [m, Nat.cast_max, Nat.cast_ofNat]
  exact max_le (by linarith) (by linarith)

theorem eventually_m_le_two_rpow :
    ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 9 : ℝ) :=
  (eventually_ge_atTop (4 ^ 9)).mono fun _ hn => m_le_two_rpow hn

/-- An exact proved comparison for the discrete logarithm, including at zero.
No real logarithm is substituted without this inequality. -/
theorem nat_log_two_le_real (n : ℕ) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb n 2

/-- Any fixed affine expression in the logarithm is eventually bounded by any
positive real power, along *all* natural orders. The coefficients need not be
positive in this auxiliary lemma. -/
theorem eventually_mul_log_add_le_rpow (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * Real.log (n : ℝ) + B ≤ (n : ℝ) ^ ε := by
  have hconst : (fun _ : ℝ => B) =o[atTop] (fun x : ℝ => x ^ ε) := by
    exact (Asymptotics.isLittleO_const_id_atTop B).comp_tendsto (tendsto_rpow_atTop hε)
  have hsum := ((isLittleO_log_rpow_atTop hε).const_mul_left A).add hconst
  have hbound := hsum.bound (by norm_num : (0 : ℝ) < 1)
  have hevent : ∀ᶠ x : ℝ in atTop, A * Real.log x + B ≤ x ^ ε := by
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    apply (le_abs_self (A * Real.log x + B)).trans
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hx0 ε)] using hx
  exact (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hevent

/-- A pointwise estimate displaying the `17/9` exponent. The three fixed
nonnegative coefficients may be chosen independently. -/
theorem scalar_bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {n : ℕ} (hn : 4 ^ 9 ≤ n) :
    a * (n : ℝ) * (m n : ℝ) ^ 8 * (Nat.log 2 n : ℝ) +
        b * (n : ℝ) ^ 2 / (m n : ℝ) + c * (n : ℝ) ≤
      (n : ℝ) ^ (17 / 9 : ℝ) *
        ((256 * a / Real.log 2) * Real.log (n : ℝ) + (b + c)) := by
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 4 ^ 9) hn)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn1
  have hr8 : ((n : ℝ) ^ (1 / 9 : ℝ)) ^ 8 = (n : ℝ) ^ (8 / 9 : ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hmul : (n : ℝ) * (n : ℝ) ^ (8 / 9 : ℝ) = (n : ℝ) ^ (17 / 9 : ℝ) := by
    calc
      (n : ℝ) * (n : ℝ) ^ (8 / 9 : ℝ) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (8 / 9 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + 8 / 9) := (Real.rpow_add hn0 _ _).symm
      _ = (n : ℝ) ^ (17 / 9 : ℝ) := by norm_num
  have hdiv : (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 9 : ℝ) = (n : ℝ) ^ (17 / 9 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hn0]
    norm_num
  have hm8 : (m n : ℝ) ^ 8 ≤ 256 * (n : ℝ) ^ (8 / 9 : ℝ) := by
    calc
      (m n : ℝ) ^ 8 ≤ (2 * (n : ℝ) ^ (1 / 9 : ℝ)) ^ 8 := by
        gcongr
        exact m_le_two_rpow hn
      _ = 256 * (n : ℝ) ^ (8 / 9 : ℝ) := by rw [mul_pow, hr8]; norm_num
  have hcut : a * (n : ℝ) * (m n : ℝ) ^ 8 * (Nat.log 2 n : ℝ) ≤
      (n : ℝ) ^ (17 / 9 : ℝ) * ((256 * a / Real.log 2) * Real.log (n : ℝ)) := by
    calc
      _ ≤ a * (n : ℝ) * (256 * (n : ℝ) ^ (8 / 9 : ℝ)) *
          (Real.log (n : ℝ) / Real.log 2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hm8 (by positivity))
          (nat_log_two_le_real n) (by positivity) (by positivity)
      _ = _ := by rw [← hmul]; ring
  have hpool : b * (n : ℝ) ^ 2 / (m n : ℝ) ≤ b * (n : ℝ) ^ (17 / 9 : ℝ) := by
    calc
      _ ≤ b * (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 9 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn0 _) (rpow_one_ninth_le_m n)
      _ = _ := by rw [mul_div_assoc, hdiv]
  have hlin : c * (n : ℝ) ≤ c * (n : ℝ) ^ (17 / 9 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hc
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (17 / 9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc
    _ ≤ (n : ℝ) ^ (17 / 9 : ℝ) * ((256 * a / Real.log 2) * Real.log (n : ℝ)) +
        b * (n : ℝ) ^ (17 / 9 : ℝ) + c * (n : ℝ) ^ (17 / 9 : ℝ) :=
      add_le_add (add_le_add hcut hpool) hlin
    _ = _ := by ring

/-- The positive gap `1/90` absorbs all fixed nonnegative coefficients. -/
theorem eventually_leftover_bound_coefficients (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) * (m n : ℝ) ^ 8 * (Nat.log 2 n : ℝ) +
          b * (n : ℝ) ^ 2 / (m n : ℝ) + c * (n : ℝ) ≤
        (n : ℝ) ^ (19 / 10 : ℝ) := by
  filter_upwards [eventually_ge_atTop (4 ^ 9),
    eventually_mul_log_add_le_rpow (256 * a / Real.log 2) (b + c)
      (by norm_num : (0 : ℝ) < 1 / 90)] with n hn hlog
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4 ^ 9) hn)
  calc
    _ ≤ (n : ℝ) ^ (17 / 9 : ℝ) *
        ((256 * a / Real.log 2) * Real.log (n : ℝ) + (b + c)) :=
      scalar_bound a b c ha hb hc hn
    _ ≤ (n : ℝ) ^ (17 / 9 : ℝ) * (n : ℝ) ^ (1 / 90 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (n : ℝ) ^ (19 / 10 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num

/-- An ordinary natural cutoff, with no filter notation in the conclusion. -/
theorem exists_cutoff_coefficients (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      a * (n : ℝ) * (m n : ℝ) ^ 8 * (Nat.log 2 n : ℝ) +
          b * (n : ℝ) ^ 2 / (m n : ℝ) + c * (n : ℝ) ≤
        (n : ℝ) ^ (19 / 10 : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_leftover_bound_coefficients a b c ha hb hc)
  exact ⟨max 1 N, le_max_left _ _, fun n hn => hN n ((le_max_right _ _).trans hn)⟩

/-- The exact CFS leftover budget, including one full extra linear term. -/
theorem exists_cutoff :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      8 * (n : ℝ) * (m n : ℝ) ^ 8 * (Nat.log 2 n : ℝ) +
          2 * (n : ℝ) ^ 2 / (m n : ℝ) + (n : ℝ) ≤
        (n : ℝ) ^ (19 / 10 : ℝ) := by
  simpa using exists_cutoff_coefficients 8 2 1 (by norm_num) (by norm_num) (by norm_num)

/-- Numerical order-approximation bridge: a cutoff at least one and, for every
larger natural order, an admissible integer parameter with the desired budget. -/
theorem exists_order_approximation :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∃ k : ℕ, 4 ≤ k ∧ n ≤ k ^ 9 ∧
      8 * (n : ℝ) * (k : ℝ) ^ 8 * (Nat.log 2 n : ℝ) +
          2 * (n : ℝ) ^ 2 / (k : ℝ) + (n : ℝ) ≤
        (n : ℝ) ^ (19 / 10 : ℝ) := by
  obtain ⟨N, hN, hbound⟩ := exists_cutoff
  exact ⟨N, hN, fun n hn => ⟨m n, four_le_m n, le_m_pow_nine n, hbound n hn⟩⟩

end CFSOrderNumerics
