import Submission.GPY.PowerRemainder

/-!
# Quadratic cancellation in the GPY Euler factor

After the elementary zeta factors are removed, the linear terms in the
mass-density Euler factor cancel.  This file proves a uniform complex
`O_k(ρ²)` bound for the remaining factor, in a form independent of prime
number theory.  The eventual convergence and analytic estimation of the
truncated divisor sums are separate issues.
-/

open Complex

set_option maxHeartbeats 3000000

namespace GPY.LocalAnalytic

open GPY.PowerRemainder

/-- Numerator after removing the two expected zeta denominator factors. -/
noncomputable def numerator (k : ℕ) (a b c : ℂ) : ℂ :=
  (1 - (k : ℂ) * (a + b - c)) * (1 - c) ^ k

/-- The two denominator factors in the normalized GPY Euler factor. -/
noncomputable def denominator (k : ℕ) (a b : ℂ) : ℂ :=
  (1 - a) ^ k * (1 - b) ^ k

/-- A positive constant controlling all the binomial remainders. -/
noncomputable def sizeBound (k : ℕ) : ℝ := 1 + (k : ℝ) + bound k

theorem sizeBound_ge_one (k : ℕ) : 1 ≤ sizeBound k := by
  have h := bound_nonneg k
  dsimp [sizeBound]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  linarith

/-- On the unit polydisk, the linear terms cancel and the numerator minus
its denominator is quadratically small. -/
theorem numerator_sub_denominator_le (k : ℕ) (a b c : ℂ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ) :
    ‖numerator k a b c - denominator k a b‖ ≤ 10 * sizeBound k ^ 2 * ρ ^ 2 := by
  let M : ℝ := sizeBound k
  let K : ℂ := k
  have hM1 : 1 ≤ M := sizeBound_ge_one k
  have hM0 : 0 ≤ M := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hKM : (k : ℝ) ≤ M := by dsimp [M, sizeBound]; linarith [bound_nonneg k]
  have hMplus : 1 + (k : ℝ) ≤ M := by
    dsimp [M, sizeBound]
    linarith [bound_nonneg k]
  have hCM : bound k ≤ M := by dsimp [M, sizeBound]; linarith
  have ha1 : ‖a‖ ≤ 1 := ha.trans hρ1
  have hb1 : ‖b‖ ≤ 1 := hb.trans hρ1
  have hc1 : ‖c‖ ≤ 1 := hc.trans hρ1
  have hA : ‖remainder k a‖ ≤ M := (norm_remainder_le k a ha1).trans hCM
  have hB : ‖remainder k b‖ ≤ M := (norm_remainder_le k b hb1).trans hCM
  have hC : ‖remainder k c‖ ≤ M := (norm_remainder_le k c hc1).trans hCM
  have hsum : ‖a + b - c‖ ≤ 3 * ρ := by
    have h1 := norm_add_le a b
    have h2 := norm_sub_le (a + b) c
    linarith
  have hLa : ‖1 - K * a‖ ≤ M := by
    have h1 := norm_sub_le (1 : ℂ) (K * a)
    have hmul : (k : ℝ) * ‖a‖ ≤ (k : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left ha1 hk0
    simp only [norm_one, norm_mul, K, Complex.norm_natCast] at h1
    dsimp [M, sizeBound]
    linarith [bound_nonneg k]
  have hLb : ‖1 - K * b‖ ≤ M := by
    have h1 := norm_sub_le (1 : ℂ) (K * b)
    have hmul : (k : ℝ) * ‖b‖ ≤ (k : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hb1 hk0
    simp only [norm_one, norm_mul, K, Complex.norm_natCast] at h1
    dsimp [M, sizeBound]
    linarith [bound_nonneg k]
  have hV : ‖1 - K * (a + b - c)‖ ≤ 3 * M := by
    have h1 := norm_sub_le (1 : ℂ) (K * (a + b - c))
    have hmul : (k : ℝ) * ‖a + b - c‖ ≤ (k : ℝ) * (3 * ρ) :=
      mul_le_mul_of_nonneg_left hsum hk0
    have hkρ : (k : ℝ) * ρ ≤ k := by
      simpa using mul_le_mul_of_nonneg_left hρ1 hk0
    simp only [norm_one, norm_mul, K, Complex.norm_natCast] at h1
    change ‖1 - (k : ℂ) * (a + b - c)‖ ≤ 3 * M
    nlinarith
  have hquad : ‖(a + b - c) * c - a * b‖ ≤ 4 * ρ ^ 2 := by
    calc
      _ ≤ ‖a + b - c‖ * ‖c‖ + ‖a‖ * ‖b‖ := by
        simpa only [norm_mul] using norm_sub_le ((a + b - c) * c) (a * b)
      _ ≤ (3 * ρ) * ρ + ρ * ρ := by gcongr
      _ = 4 * ρ ^ 2 := by ring
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ρ - 1)]
  have ha2 : ‖a‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha _
  have hb2 : ‖b‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb _
  have hc2 : ‖c‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc _
  let q0 : ℂ := K ^ 2 * ((a + b - c) * c - a * b)
  let q1 : ℂ := (1 - K * (a + b - c)) * c ^ 2 * remainder k c
  let q2 : ℂ := (1 - K * a) * b ^ 2 * remainder k b
  let q3 : ℂ := (1 - K * b) * a ^ 2 * remainder k a
  let q4 : ℂ := a ^ 2 * b ^ 2 * remainder k a * remainder k b
  have hq0 : ‖q0‖ ≤ 4 * M ^ 2 * ρ ^ 2 := by
    calc
      _ = (k : ℝ) ^ 2 * ‖(a + b - c) * c - a * b‖ := by
        simp [q0, K, norm_mul, norm_pow]
      _ ≤ M ^ 2 * (4 * ρ ^ 2) := by gcongr
      _ = _ := by ring
  have hq1 : ‖q1‖ ≤ 3 * M ^ 2 * ρ ^ 2 := by
    calc
      _ = ‖1 - K * (a + b - c)‖ * ‖c‖ ^ 2 * ‖remainder k c‖ := by
        simp [q1, norm_mul, norm_pow]
      _ ≤ (3 * M) * ρ ^ 2 * M := by gcongr
      _ = _ := by ring
  have hq2 : ‖q2‖ ≤ M ^ 2 * ρ ^ 2 := by
    calc
      _ = ‖1 - K * a‖ * ‖b‖ ^ 2 * ‖remainder k b‖ := by
        simp [q2, norm_mul, norm_pow]
      _ ≤ M * ρ ^ 2 * M := by gcongr
      _ = _ := by ring
  have hq3 : ‖q3‖ ≤ M ^ 2 * ρ ^ 2 := by
    calc
      _ = ‖1 - K * b‖ * ‖a‖ ^ 2 * ‖remainder k a‖ := by
        simp [q3, norm_mul, norm_pow]
      _ ≤ M * ρ ^ 2 * M := by gcongr
      _ = _ := by ring
  have hq4 : ‖q4‖ ≤ M ^ 2 * ρ ^ 2 := by
    calc
      _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖remainder k a‖ * ‖remainder k b‖ := by
        simp [q4, norm_mul, norm_pow]
      _ ≤ ρ ^ 2 * ρ ^ 2 * M * M := by gcongr
      _ ≤ ρ ^ 2 * 1 * M * M := by gcongr
      _ = _ := by ring
  have heq : numerator k a b c - denominator k a b = q0 + q1 - q2 - q3 - q4 := by
    dsimp [numerator, denominator, q0, q1, q2, q3, q4, K]
    rw [one_sub_pow k a, one_sub_pow k b, one_sub_pow k c]
    ring
  rw [heq]
  calc
    _ ≤ ‖q0‖ + ‖q1‖ + ‖q2‖ + ‖q3‖ + ‖q4‖ := by
      have h01 := norm_add_le q0 q1
      have h2 := norm_sub_le (q0 + q1) q2
      have h3 := norm_sub_le (q0 + q1 - q2) q3
      have h4 := norm_sub_le (q0 + q1 - q2 - q3) q4
      linarith
    _ ≤ 10 * sizeBound k ^ 2 * ρ ^ 2 := by dsimp [M] at *; nlinarith

/-- The zeta-denominator factors stay uniformly away from zero on the
half-unit bidisk. -/
theorem denominator_norm_lower (k : ℕ) (a b : ℂ)
    (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ (2 * k) ≤ ‖denominator k a b‖ := by
  have ha' : (1 / 2 : ℝ) ≤ ‖1 - a‖ := by
    have h := norm_sub_norm_le (1 : ℂ) a
    simp only [norm_one] at h
    linarith
  have hb' : (1 / 2 : ℝ) ≤ ‖1 - b‖ := by
    have h := norm_sub_norm_le (1 : ℂ) b
    simp only [norm_one] at h
    linarith
  have hprod := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ha' k)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hb' k)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k) (pow_nonneg (norm_nonneg _) k)
  simp only [denominator, norm_mul, norm_pow]
  simpa only [← pow_add, show 2 * k = k + k by omega] using hprod

/-- A fixed bound for the normalized two-variable local factor. -/
noncomputable def normalizedBound (k : ℕ) : ℝ :=
  10 * sizeBound k ^ 2 / (1 / 2 : ℝ) ^ (2 * k)

theorem normalizedBound_nonneg (k : ℕ) : 0 ≤ normalizedBound k := by
  unfold normalizedBound
  positivity

/-- After removing the zeta factors, the generic distinct-residue Euler
factor is `1 + O_k(ρ²)`, uniformly for three small complex inputs. -/
theorem normalized_factor_sub_one_le (k : ℕ) (a b c : ℂ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ) :
    ‖numerator k a b c / denominator k a b - 1‖ ≤
      normalizedBound k * ρ ^ 2 := by
  have hhalf : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k) := by positivity
  have hden := denominator_norm_lower k a b (ha.trans hρ1) (hb.trans hρ1)
  have hden0 : denominator k a b ≠ 0 := by
    apply norm_ne_zero_iff.mp
    exact ne_of_gt (lt_of_lt_of_le hhalf hden)
  have hnum := numerator_sub_denominator_le k a b c ρ hρ0 (by linarith) ha hb hc
  have hupper : 0 ≤ 10 * sizeBound k ^ 2 * ρ ^ 2 := by positivity
  have hdiv := div_le_div₀ hupper hnum hhalf hden
  have heq : numerator k a b c / denominator k a b - 1 =
      (numerator k a b c - denominator k a b) / denominator k a b := by
    field_simp
  rw [heq, norm_div]
  calc
    _ ≤ (10 * sizeBound k ^ 2 * ρ ^ 2) / (1 / 2 : ℝ) ^ (2 * k) := hdiv
    _ = normalizedBound k * ρ ^ 2 := by unfold normalizedBound; ring

#print axioms numerator_sub_denominator_le
#print axioms denominator_norm_lower
#print axioms normalized_factor_sub_one_le

end GPY.LocalAnalytic
