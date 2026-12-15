import Submission.AgentAK_Counting

/-!
# Power budgets for the mixed-collision calculation

These deterministic inequalities expose the quantitative slack in the
`3/8` schedule.  They do not assume a prime-counting theorem or any
probability statement.
-/

namespace AgentAK

/-- The product-resolution eligibility condition is equivalent to a
quadratic inequality on the stage indices in the direction needed here. -/
theorem eligibleStages_quadratic (i j : ℕ) (h : eligibleStages i j) :
    3*i^2 < 7 + 2*j^2 := by
  have hp := h.2
  change 2^(5*i^2) < 2^7 * 2^(2*j^2) * 2^(2*i^2) at hp
  rw [← pow_add, ← pow_add] at hp
  have he := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hp
  omega

/-- Contribution of the inverse-tail-length term, with room for a factor
`2^(2j)` and a generous numerical constant. -/
theorem mixed_budget_precision (i j : ℕ) (hj : 50 ≤ j) (h : eligibleStages i j) :
    64*primeTop j*primeTop i*mixedWindow i j*realPrecision i*2^(2*j) ≤
      realPrecision j*threeEighthsPopulation j := by
  have he := eligibleStages_quadratic i j h
  have hsub : (7+2*j^2-3*i^2)+3*i^2 = 7+2*j^2 := by omega
  have hj2 : j ≤ 2*j^2 := by nlinarith
  have hquad : 4*i^2 + 3*j + 13 ≤ 3*j^2 := by
    have hh : j*j ≥ 50*j := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left j hj
    nlinarith
  have hexp : 13 + 4*j^2 + 4*i^2 + 2*j ≤ 5*j^2 + (2*j^2-j) := by
    omega
  have hp : (2 : ℕ)^(13 + 4*j^2 + 4*i^2 + 2*j) ≤
      2^(5*j^2 + (2*j^2-j)) := Nat.pow_le_pow_right (by norm_num) hexp
  have hleft : 64*primeTop j*primeTop i*mixedWindow i j*realPrecision i*2^(2*j) =
      2^(13 + 4*j^2 + 4*i^2 + 2*j) := by
    unfold primeTop mixedWindow realPrecision
    change 2^6 * 2^(2*j^2) * 2^(2*i^2) * 2^(7+2*j^2-3*i^2) *
      2^(5*i^2) * 2^(2*j) = _
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hright : realPrecision j*threeEighthsPopulation j =
      2^(5*j^2 + (2*j^2-j)) := by
    unfold realPrecision threeEighthsPopulation
    rw [← pow_add]
  rw [hleft, hright]
  exact hp

/-- Contribution of the coarse high-frequency term. -/
theorem mixed_budget_frequency (i j : ℕ) (hj : 50 ≤ j) (h : eligibleStages i j) :
    4096*(primeTop j)^2*primeTop i*mixedWindow i j*2^(2*j) ≤
      realPrecision j*threeEighthsPopulation j := by
  have he := eligibleStages_quadratic i j h
  have hsub : (7+2*j^2-3*i^2)+3*i^2 = 7+2*j^2 := by omega
  have hj2 : j ≤ 2*j^2 := by nlinarith
  have hquad : 3*j + 19 ≤ j^2 + i^2 := by
    have hh : j*j ≥ 50*j := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left j hj
    nlinarith
  have hexp : 19 + 6*j^2 + 2*j ≤ 5*j^2+(2*j^2-j)+i^2 := by omega
  have hexp' : 12 + 4*j^2 + 2*i^2 + (7+2*j^2-3*i^2) + 2*j ≤
      5*j^2+(2*j^2-j) := by omega
  have hp : (2 : ℕ)^(12 + 4*j^2 + 2*i^2 + (7+2*j^2-3*i^2) + 2*j) ≤
      2^(5*j^2 + (2*j^2-j)) := Nat.pow_le_pow_right (by norm_num) hexp'
  have hleft : 4096*(primeTop j)^2*primeTop i*mixedWindow i j*2^(2*j) =
      2^(12 + 4*j^2 + 2*i^2 + (7+2*j^2-3*i^2) + 2*j) := by
    unfold primeTop mixedWindow
    change 2^12 * (2^(2*j^2))^2 * 2^(2*i^2) * 2^(7+2*j^2-3*i^2) *
      2^(2*j) = _
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  have hright : realPrecision j*threeEighthsPopulation j =
      2^(5*j^2 + (2*j^2-j)) := by
    unfold realPrecision threeEighthsPopulation
    rw [← pow_add]
  rw [hleft, hright]
  exact hp

/-- Combined natural-number budget for *twice* the expected number of
candidate collisions in one eligible lower stage. -/
theorem mixed_combined_budget (i j : ℕ) (hj : 50 ≤ j) (h : eligibleStages i j) :
    2 * (primeTop j*primeTop i*(3*mixedWindow i j)) *
      (4*realPrecision i + 256*primeTop j) * 2^(2*j) ≤
      realPrecision j*threeEighthsPopulation j := by
  let X := primeTop j*primeTop i*mixedWindow i j*realPrecision i*2^(2*j)
  let Y := (primeTop j)^2*primeTop i*mixedWindow i j*2^(2*j)
  let R := realPrecision j*threeEighthsPopulation j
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

#print axioms eligibleStages_quadratic
#print axioms mixed_budget_precision
#print axioms mixed_budget_frequency
#print axioms mixed_combined_budget

end AgentAK
