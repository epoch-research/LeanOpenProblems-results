import Submission.Interfaces

/-! # Numerical bounds for the three splitting tables -/

namespace VDW

open Filter

/-- Once `n ≥ M`, one spare power of `n` absorbs the constant `M`. -/
private lemma absorb_factor {n M a b : ℕ} (hn : 1 ≤ n) (hM : M ≤ n) (hab : a < b) :
    M * n^a ≤ n^b := calc
  M * n^a ≤ n * n^a := Nat.mul_le_mul_right _ hM
  _ = n^(a+1) := (pow_succ' n a).symm
  _ ≤ n^b := pow_le_pow_right₀ hn hab

private lemma log_four_bound : Real.log 4 ≤ 3 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- The low cost for `2^r` tests is small if the mass covers `8r` times the
Chernoff denominator. -/
private lemma low_cost {m p u r : ℕ} (hp : 0 < p) (hu : 0 < u) (hr : 0 < r)
    (hm : 32 * p * u * r ≤ m) :
    2 * ((2^r : ℕ) : ℝ) * Real.exp (-(m : ℝ) / (4 * p * u)) < 1 / 4 := by
  have hm' : (32 : ℝ) * p * u * r ≤ m := by exact_mod_cast hm
  have hscale : 8 * (r : ℝ) ≤ m / (4 * (p : ℝ) * u) :=
    (le_div_iff₀ (by positivity)).2 (by linarith only [hm'])
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have htwo : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Nat.cast_pow, Nat.cast_ofNat, lt_div_iff₀ (by norm_num)]
  apply (Real.log_lt_log_iff (by positivity) zero_lt_one).mp
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_exp, Real.log_one, neg_div]
  linarith only [log_four_bound, htwo, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) r),
    hscale, hr']

/-- A lower bound on `log p` that pays for the high-term prefactor `(C^k)^2 * 2^k`
when the budget is `k / d`. -/
private noncomputable def logThreshold (C d : ℕ) : ℝ :=
  4 * (d : ℝ) * (2 * Real.log C + Real.log 2 + 4)

private lemma choose_parameter (C d : ℕ) :
    ∃ p : ℕ, 2 ≤ p ∧ logThreshold C d ≤ Real.log p := by
  obtain ⟨p, hp⟩ := exists_nat_ge (max 2 (Real.exp (logThreshold C d)))
  have htwo : (2 : ℝ) ≤ p := (le_max_left _ _).trans hp
  refine ⟨p, by exact_mod_cast htwo, (Real.le_log_iff_exp_le (by linarith)).2 ?_⟩
  exact (le_max_right _ _).trans hp

/-- Integer division loses at most a factor two once the quotient is nonzero. -/
private lemma div_budget {k d : ℕ} (hd : 0 < d) (hk : d ≤ k) : k ≤ 2 * d * (k / d) := by
  have hb : 1 ≤ k / d := (Nat.one_le_div_iff hd).2 hk
  calc
    k ≤ d * (k / d + 1) := (Nat.lt_mul_div_succ k hd).le
    _ ≤ d * (k / d + k / d) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)
    _ = _ := by ring

private lemma high_cost {C k d p : ℕ} (hC : 0 < C) (hd : 0 < d) (hk : d ≤ k)
    (hp : logThreshold C d ≤ Real.log p) :
    (((C^k)^2 : ℕ) : ℝ) * (2 : ℝ)^k * Real.exp (-((k / d : ℕ) : ℝ) * Real.log p / 2) < 1 / 4 := by
  have hbudget : (k : ℝ) ≤ 2 * (d : ℝ) * ((k / d : ℕ) : ℝ) := by
    exact_mod_cast div_budget hd hk
  have hcoeff : 0 ≤ 2 * Real.log (C : ℝ) + Real.log 2 + 4 := by positivity
  unfold logThreshold at hp
  have hscale : (k : ℝ) * (2 * Real.log C + Real.log 2 + 4) ≤
      ((k / d : ℕ) : ℝ) * Real.log p / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hbudget hcoeff,
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) (k / d))]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hd.trans_le hk)
  simp only [Nat.cast_pow, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  apply (Real.log_lt_log_iff (by positivity) zero_lt_one).mp
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_exp, Real.log_one,
    Nat.cast_ofNat]
  linarith only [hscale, hk', log_four_bound]

/-- The first stage has no high tests. After clearing the division by two,
its low estimate only needs `128 * n^58 ≤ n^60`. -/
private lemma first_probability {n : ℕ} (hn : 128 ≤ n) :
    ProbSmall (K n) (K n / 2) (T n) 2 0 (Tests₁ n) 0 := by
  have hn1 : 1 ≤ n := by omega
  have hm : 32 * 2 * T n * n^22 ≤ K n / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    calc
      32 * 2 * T n * n^22 * 2 = 128 * n^58 := by unfold T; ring
      _ ≤ K n := absorb_factor hn1 hn (by decide : 58 < 60)
  have hlow := low_cost (by decide : 0 < 2) (pow_pos hn1 36) (pow_pos hn1 22) hm
  unfold ProbSmall
  simp only [Nat.cast_zero, zero_mul, add_zero]
  exact hlow.trans (by norm_num)

/-- The second and third stages have mass `n^b`, `2^(n^a)` low tests and the
same high prefactor. Their low costs are negligible once `64 * p ≤ n` and `a < b`. -/
private lemma later_probability {C n p d a b : ℕ} (hC : 0 < C) (hn : 1 ≤ n) (hp : 0 < p)
    (hpn : 64 * p ≤ n) (hd : 0 < d) (hdk : d ≤ K n) (hab : a < b)
    (hl : logThreshold C d ≤ Real.log p) :
    ProbSmall (K n) (n^b) 2 p (K n / d) (2^(n^a)) ((N C n)^2) := by
  have hm : 32 * p * 2 * n^a ≤ n^b := calc
    32 * p * 2 * n^a = (64 * p) * n^a := by ring
    _ ≤ n^b := absorb_factor hn hpn hab
  have hlow := low_cost hp (by decide : 0 < 2) (pow_pos hn a) hm
  have hhigh := high_cost hC hd hdk hl
  exact (add_lt_add hlow hhigh).trans (by norm_num)

/-- Fix the table parameters successively (independently of `n`), then take `n`
large enough to absorb the constants in all three low costs. -/
theorem table_costs : CostsGoal := by
  intro tables C hC
  obtain ⟨s, hs, hslog⟩ := choose_parameter C 64
  obtain ⟨t, ht, htlog⟩ := choose_parameter C (64 * s)
  refine ⟨s, t, ?_⟩
  filter_upwards [eventually_ge_atTop (128 : ℕ), eventually_ge_atTop (64 * s),
    eventually_ge_atTop (64 * t)] with n hn hns hnt
  have hn1 : 1 ≤ n := by omega
  have hnk : n ≤ K n := Nat.le_self_pow (by decide : 60 ≠ 0) n
  have hd : 64 ≤ K n := (show 64 ≤ n by omega).trans hnk
  refine ⟨hs, ht, by omega, ?_, ?_, ?_⟩
  · exact tables _ _ _ _ _ _ _ (pow_pos hn1 36) (by decide) (first_probability hn)
  · apply tables _ _ _ _ _ _ _ (by decide : 0 < 2) hs
    exact later_probability (by omega) hn1 (by omega) hns (by decide) hd
      (by decide : 33 < 36) hslog
  · apply tables _ _ _ _ _ _ _ (by decide : 0 < 2) ht
    exact later_probability (by omega) hn1 (by omega) hnt (by omega) (hns.trans hnk)
      (by decide : 42 < 45) htlog

end VDW
