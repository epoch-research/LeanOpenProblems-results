import Submission.LocalDefs

/-!
# A three-point inequality for the gcd-normalized logarithmic kernel

The gcd/lcm identity gives
`gcd a c * gcd b c ∣ c * gcd a b`, hence the triangle inequality for `logQ`
when all three arguments are positive. For a distinct positive pair with equal
exponents at `2`, the quotients by the gcd are distinct positive odd integers.
Their sum is at least `4`, giving `logQ a b ≤ 2 * logK a b`.

Combining this comparison with `logK a b ≤ logQ a b` yields the factor-two
three-point inequality. No local prime-kernel identities are used here.
-/

namespace Erdos126.Arithmetic

/-- The gcd product needed for the multiplicative triangle inequality. This
is a divisibility statement, not in general an equality. -/
lemma gcd_mul_gcd_dvd_mul_gcd (a b c : ℕ) :
    Nat.gcd a c * Nat.gcd b c ∣ c * Nat.gcd a b := by
  rw [← Nat.gcd_mul_lcm (Nat.gcd a c) (Nat.gcd b c), Nat.mul_comm c]
  apply Nat.mul_dvd_mul
  · exact Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left a c))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left b c))
  · exact Nat.lcm_dvd (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_right b c)

/-- The ordinary triangle inequality for `logQ`. Positivity of the middle
argument `c` is essential; distinctness is not needed. -/
theorem logQ_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    logQ a b ≤ logQ a c + logQ b c := by
  have hgab : (0 : ℝ) < Nat.gcd a b := by
    exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hgac : (0 : ℝ) < Nat.gcd a c := by
    exact_mod_cast Nat.gcd_pos_of_pos_left c ha
  have hgbc : (0 : ℝ) < Nat.gcd b c := by
    exact_mod_cast Nat.gcd_pos_of_pos_left c hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hab : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have hac : (0 : ℝ) < ((a + c : ℕ) : ℝ) := by positivity
  have hbc : (0 : ℝ) < ((b + c : ℕ) : ℝ) := by positivity
  have hgcd : (Nat.gcd a c : ℝ) * (Nat.gcd b c : ℝ) ≤
      (c : ℝ) * (Nat.gcd a b : ℝ) := by
    exact_mod_cast Nat.le_of_dvd
      (Nat.mul_pos hc (Nat.gcd_pos_of_pos_left b ha))
      (gcd_mul_gcd_dvd_mul_gcd a b c)
  have hsum : (c : ℝ) * ((a + b : ℕ) : ℝ) ≤
      ((a + c : ℕ) : ℝ) * ((b + c : ℕ) : ℝ) := by
    have h : c * (a + b) ≤ (a + c) * (b + c) := by nlinarith
    exact_mod_cast h
  have hdlog := Real.log_le_log (mul_pos hgac hgbc) hgcd
  have hslog := Real.log_le_log (mul_pos hcR hab) hsum
  rw [Real.log_mul hgac.ne' hgbc.ne', Real.log_mul hcR.ne' hgab.ne'] at hdlog
  rw [Real.log_mul hcR.ne' hab.ne', Real.log_mul hac.ne' hbc.ne'] at hslog
  unfold logQ
  linarith

/-- The multiplicative triangle inequality for the real quotient
`Q(a,b) = (a+b) / gcd(a,b)`. All divisions here are real divisions. -/
theorem sum_div_gcd_le_mul {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((a + b : ℕ) : ℝ) / (Nat.gcd a b : ℝ) ≤
      (((a + c : ℕ) : ℝ) / (Nat.gcd a c : ℝ)) *
        (((b + c : ℕ) : ℝ) / (Nat.gcd b c : ℝ)) := by
  have hgab : (0 : ℝ) < Nat.gcd a b := by
    exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hgac : (0 : ℝ) < Nat.gcd a c := by
    exact_mod_cast Nat.gcd_pos_of_pos_left c ha
  have hgbc : (0 : ℝ) < Nat.gcd b c := by
    exact_mod_cast Nat.gcd_pos_of_pos_left c hb
  have hab : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have hac : (0 : ℝ) < ((a + c : ℕ) : ℝ) := by positivity
  have hbc : (0 : ℝ) < ((b + c : ℕ) : ℝ) := by positivity
  have hacQ := div_pos hac hgac
  have hbcQ := div_pos hbc hgbc
  apply (Real.log_le_log_iff (div_pos hab hgab) (mul_pos hacQ hbcQ)).mp
  rw [Real.log_mul hacQ.ne' hbcQ.ne', Real.log_div hab.ne' hgab.ne',
    Real.log_div hac.ne' hgac.ne', Real.log_div hbc.ne' hgbc.ne']
  exact logQ_triangle ha hb hc

/-- Equal exponents at `2` force the distinct positive gcd-normalized
arguments to be odd, so their sum is at least `4`. -/
lemma four_mul_gcd_le_add_of_factorization_two_eq {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hv : a.factorization 2 = b.factorization 2) :
    4 * Nat.gcd a b ≤ a + b := by
  let g := Nat.gcd a b
  let u := a / g
  let v := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hgu : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgv : g * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hvpos : 0 < v := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have huv : u ≠ v := by
    intro h
    apply hab
    rw [← hgu, ← hgv, h]
  have hgval : g.factorization 2 = a.factorization 2 := by
    dsimp [g]
    rw [Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply, hv, min_self]
  have huval : u.factorization 2 = 0 := by
    dsimp [u]
    rw [Nat.factorization_div (Nat.gcd_dvd_left a b), Finsupp.tsub_apply, hgval,
      Nat.sub_self]
  have hvval : v.factorization 2 = 0 := by
    dsimp [v]
    rw [Nat.factorization_div (Nat.gcd_dvd_right a b), Finsupp.tsub_apply, hgval, hv,
      Nat.sub_self]
  have huodd : ¬2 ∣ u := by
    rw [Nat.prime_two.dvd_iff_one_le_factorization hu.ne', huval]
    omega
  have hvodd : ¬2 ∣ v := by
    rw [Nat.prime_two.dvd_iff_one_le_factorization hvpos.ne', hvval]
    omega
  have hsum : 4 ≤ u + v := by
    simp only [Nat.dvd_iff_mod_eq_zero] at huodd hvodd
    omega
  calc
    4 * Nat.gcd a b = g * 4 := Nat.mul_comm _ _
    _ ≤ g * (u + v) := Nat.mul_le_mul_left g hsum
    _ = a + b := by rw [mul_add, hgu, hgv]

/-- Nonnegativity of `logQ` only needs positivity of its first argument. -/
lemma logQ_nonneg {a b : ℕ} (ha : 0 < a) : 0 ≤ logQ a b := by
  apply sub_nonneg.mpr
  apply Real.log_le_log
  · exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  · exact_mod_cast (Nat.gcd_le_left b ha).trans (Nat.le_add_right a b)

/-- The lower bound on `logQ` when the correction at `2` is present. -/
lemma two_log_two_le_logQ_of_factorization_two_eq {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hv : a.factorization 2 = b.factorization 2) :
    2 * Real.log 2 ≤ logQ a b := by
  have hg : (0 : ℝ) < Nat.gcd a b := by
    exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hcast : (4 : ℝ) * Nat.gcd a b ≤ ((a + b : ℕ) : ℝ) := by
    exact_mod_cast four_mul_gcd_le_add_of_factorization_two_eq ha hb hab hv
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 4) hg) hcast
  rw [Real.log_mul (by norm_num) hg.ne'] at hlog
  have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hfour] at hlog
  unfold logQ
  linarith

/-- Removing the nonnegative correction at `2` can only decrease the kernel. -/
theorem logK_le_logQ (a b : ℕ) : logK a b ≤ logQ a b := by
  unfold logK
  split_ifs
  · exact sub_le_self _ (Real.log_nonneg (by norm_num))
  · simp

/-- Off the diagonal, the correction at `2` loses at most a factor of two. -/
theorem logQ_le_two_logK {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logQ a b ≤ 2 * logK a b := by
  by_cases hv : a.factorization 2 = b.factorization 2
  · have h := two_log_two_le_logQ_of_factorization_two_eq ha hb hab hv
    rw [logK, if_pos hv]
    linarith
  · rw [logK, if_neg hv, sub_zero]
    have h := logQ_nonneg (b := b) ha
    linarith

/-- The factor-two three-point inequality for positive pairwise distinct
arguments. The proof in fact does not need `a ≠ b`, only `a ≠ c` and `b ≠ c`.
An ordinary factor-one triangle inequality for `logK` is false. -/
theorem logK_threepoint {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (_hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    logK a b ≤ 2 * (logK a c + logK b c) := by
  calc
    logK a b ≤ logQ a b := logK_le_logQ a b
    _ ≤ logQ a c + logQ b c := logQ_triangle ha hb hc
    _ ≤ 2 * logK a c + 2 * logK b c :=
      add_le_add (logQ_le_two_logK ha hc hac) (logQ_le_two_logK hb hc hbc)
    _ = 2 * (logK a c + logK b c) := by ring

end Erdos126.Arithmetic
