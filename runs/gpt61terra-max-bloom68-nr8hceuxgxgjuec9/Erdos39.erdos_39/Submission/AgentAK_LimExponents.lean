import Submission.AgentAK_LimCounting

/-!
# Critical-ratio mixed-collision power budgets

The cubic correction in the precision exponent supplies summable slack at
exactly `1 + sqrt 2`.  This file proves the corresponding finite power
inequalities for the actual variable-precision stages.
-/

open AgentAK

namespace AgentAKLim

/-- Eligibility forces the lower precision exponent to be below the
product-resolution threshold. -/
theorem eligibleStages_exponent (i j : ℕ) (h : eligibleStages i j) :
    precisionExponent i < 7 + primeExponent j + primeExponent i := by
  have hp := h.2
  rw [primeTop_eq_pow, primeTop_eq_pow] at hp
  change 2^(precisionExponent i) <
    2^7 * 2^(primeExponent j) * 2^(primeExponent i) at hp
  rw [← pow_add, ← pow_add] at hp
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hp

/-- The near-product criterion, together with the critical square-root
precision, controls the lower prime exponent in terms of the upper one. -/
theorem eligible_critical_bound (i j : ℕ) (h : eligibleStages i j) :
    2*(primeExponent i : ℝ) ≤ Real.sqrt 2*(primeExponent j : ℝ) + 14 := by
  have he := eligibleStages_exponent i j h
  have heR : (precisionExponent i : ℝ) <
      7+(primeExponent j : ℝ)+(primeExponent i : ℝ) := by exact_mod_cast he
  have hl := precisionExponent_lower i
  have hnon : (0 : ℝ) ≤ 10*(i : ℝ)^3 := by positivity
  have ht : Real.sqrt 2*(primeExponent i : ℝ) ≤ (primeExponent j : ℝ)+7 := by
    nlinarith only [heR, hl, hnon]
  have hmult := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg 2)
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hh : Real.sqrt 2 * (Real.sqrt 2 * (primeExponent i : ℝ)) =
      2*(primeExponent i : ℝ) := by
    rw [← mul_assoc, ← pow_two, hs]
  rw [hh] at hmult
  have hroot := sqrt_two_lt_two
  nlinarith only [hmult, hroot]

/-- The cubic precision correction pays for all linear and quadratic
losses, including the `2^(-2j)` probability budget. -/
theorem cubic_slack (j : ℕ) (hj : 10 ≤ j) :
    j^2 + 2*j + 27 ≤ 10*j^3 := by
  have hs := Nat.mul_le_mul_left j hj
  have hc := Nat.mul_le_mul_right (j^2) hj
  nlinarith [hs, hc]

theorem square_le_primeExponent (j : ℕ) (hj : 1 ≤ j) : j^2 ≤ primeExponent j := by
  have hjpos : 0 < j := by omega
  have hpos' : 0 < j^2 := pow_pos hjpos 2
  have hpos : 1 ≤ j^2 := by omega
  have hh := Nat.mul_le_mul_right (j^2) hpos
  have heq : j^2*j^2 = j^4 := by ring
  rw [heq] at hh
  unfold primeExponent
  omega

/-- Exponent inequality for the inverse-tail-length probability term. -/
theorem critical_precision_exponent_budget (i j : ℕ) (hj : 10 ≤ j)
    (h : eligibleStages i j) :
    13 + 2*primeExponent j + 2*primeExponent i + 2*j ≤
      precisionExponent j + (primeExponent j-j^2) := by
  have hcrit := eligible_critical_bound i j h
  have hlow := precisionExponent_lower j
  have hslackN := cubic_slack j hj
  have hslack : (j : ℝ)^2 + 2*j + 27 ≤ 10*(j : ℝ)^3 := by exact_mod_cast hslackN
  have hreal : ((13 + 2*primeExponent j + 2*primeExponent i + 2*j + j^2 : ℕ) : ℝ) ≤
      ((precisionExponent j + primeExponent j : ℕ) : ℝ) := by
    push_cast
    nlinarith only [hcrit, hlow, hslack]
  have hnat : 13 + 2*primeExponent j + 2*primeExponent i + 2*j + j^2 ≤
      precisionExponent j + primeExponent j := by exact_mod_cast hreal
  have hpop := square_le_primeExponent j (by omega)
  have hsub : primeExponent j-j^2+j^2 = primeExponent j := Nat.sub_add_cancel hpop
  omega

/-- Power budget for the inverse-tail-length term. -/
theorem mixed_budget_precision (i j : ℕ) (hj : 10 ≤ j) (h : eligibleStages i j) :
    64*primeTop j*primeTop i*mixedWindow i j*realPrecision i*2^(2*j) ≤
      realPrecision j*limPopulation j := by
  have he := eligibleStages_exponent i j h
  have hsub : (7+primeExponent j+primeExponent i-precisionExponent i)+precisionExponent i =
      7+primeExponent j+primeExponent i := Nat.sub_add_cancel (le_of_lt he)
  have hp : (2 : ℕ)^(13 + 2*primeExponent j + 2*primeExponent i + 2*j) ≤
      2^(precisionExponent j + (primeExponent j-j^2)) :=
    Nat.pow_le_pow_right (by norm_num) (critical_precision_exponent_budget i j hj h)
  have hleft : 64*primeTop j*primeTop i*mixedWindow i j*realPrecision i*2^(2*j) =
      2^(13 + 2*primeExponent j + 2*primeExponent i + 2*j) := by
    rw [primeTop_eq_pow, primeTop_eq_pow]
    unfold mixedWindow realPrecision
    change 2^6 * 2^(primeExponent j) * 2^(primeExponent i) *
      2^(7+primeExponent j+primeExponent i-precisionExponent i) *
      2^(precisionExponent i) * 2^(2*j) = _
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hright : realPrecision j*limPopulation j =
      2^(precisionExponent j + (primeExponent j-j^2)) := by
    rw [limPopulation_eq_pow]
    unfold realPrecision
    rw [← pow_add]
  rw [hleft, hright]
  exact hp

/-- Power budget for the coarsely bounded high-frequency term. -/
theorem mixed_budget_frequency (i j : ℕ) (hj : 10 ≤ j) (h : eligibleStages i j) :
    4096*(primeTop j)^2*primeTop i*mixedWindow i j*2^(2*j) ≤
      realPrecision j*limPopulation j := by
  have he := eligibleStages_exponent i j h
  have hsub : (7+primeExponent j+primeExponent i-precisionExponent i)+precisionExponent i =
      7+primeExponent j+primeExponent i := Nat.sub_add_cancel (le_of_lt he)
  have hpop := square_le_primeExponent j (by omega)
  have hpopsub : primeExponent j-j^2+j^2 = primeExponent j := Nat.sub_add_cancel hpop
  have hbi := precisionExponent_ge_twice i
  have hbj := precisionExponent_ge_twice j
  have hslack := cubic_slack j hj
  have hexp : 12 + 2*primeExponent j + primeExponent i +
      (7+primeExponent j+primeExponent i-precisionExponent i) + 2*j ≤
      precisionExponent j + (primeExponent j-j^2) := by omega
  have hp : (2 : ℕ)^(12 + 2*primeExponent j + primeExponent i +
      (7+primeExponent j+primeExponent i-precisionExponent i) + 2*j) ≤
      2^(precisionExponent j + (primeExponent j-j^2)) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  have hleft : 4096*(primeTop j)^2*primeTop i*mixedWindow i j*2^(2*j) =
      2^(12 + 2*primeExponent j + primeExponent i +
        (7+primeExponent j+primeExponent i-precisionExponent i) + 2*j) := by
    rw [primeTop_eq_pow, primeTop_eq_pow]
    unfold mixedWindow
    change 2^12 * (2^(primeExponent j))^2 * 2^(primeExponent i) *
      2^(7+primeExponent j+primeExponent i-precisionExponent i) * 2^(2*j) = _
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  have hright : realPrecision j*limPopulation j =
      2^(precisionExponent j + (primeExponent j-j^2)) := by
    rw [limPopulation_eq_pow]
    unfold realPrecision
    rw [← pow_add]
  rw [hleft, hright]
  exact hp

/-- Combined natural-number budget for twice the expected contribution of
one eligible lower stage. -/
theorem mixed_combined_budget (i j : ℕ) (hj : 10 ≤ j) (h : eligibleStages i j) :
    2 * (primeTop j*primeTop i*(3*mixedWindow i j)) *
      (4*realPrecision i + 256*primeTop j) * 2^(2*j) ≤
      realPrecision j*limPopulation j := by
  let X := primeTop j*primeTop i*mixedWindow i j*realPrecision i*2^(2*j)
  let Y := (primeTop j)^2*primeTop i*mixedWindow i j*2^(2*j)
  let R := realPrecision j*limPopulation j
  have hX : 64*X ≤ R := by simpa [X, R, mul_assoc] using mixed_budget_precision i j hj h
  have hY : 4096*Y ≤ R := by simpa [Y, R, mul_assoc] using mixed_budget_frequency i j hj h
  have ha : 2*(24*X) ≤ R := by
    calc
      _ = 48*X := by ring
      _ ≤ 64*X := Nat.mul_le_mul_right X (by norm_num)
      _ ≤ R := hX
  have hb : 2*(1536*Y) ≤ R := by
    calc
      _ = 3072*Y := by ring
      _ ≤ 4096*Y := Nat.mul_le_mul_right Y (by norm_num)
      _ ≤ R := hY
  have hsum : 24*X + 1536*Y ≤ R := by omega
  convert hsum using 1; dsimp [X, Y, R]; ring

#print axioms eligibleStages_exponent
#print axioms eligible_critical_bound
#print axioms cubic_slack
#print axioms critical_precision_exponent_budget
#print axioms mixed_budget_precision
#print axioms mixed_budget_frequency
#print axioms mixed_combined_budget

end AgentAKLim
