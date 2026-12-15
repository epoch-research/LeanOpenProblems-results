import Submission.VariableBins970

/-!
# A fixed-polynomial Jacobsthal bound

The variable-order multiblock sieve combines a uniformly bounded Mertens
mass in every bin with a geometric choice of error budgets.  The number of
retained tuples is a fixed power of `k+2`, yielding a fixed-polynomial
interval bound.  No quadratic estimate is asserted.
-/

open Finset
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Multiscale

namespace Erdos970Variable

/-- An explicit natural interval length from the variable-order sieve. -/
def polynomialLength (E k : ℕ) : ℕ :=
  2 * (2*E)^(binDepth k+2) *
    ((binDepth k+2+1) * 2^((20*E+88)*baseLog k) + 1)

/-- A single constant gives an actual interval bound for every `k` and every
signed integer start. -/
theorem exists_polynomial_length_interval :
    ∃ E : ℕ, 0 < E ∧ ∀ k : ℕ, IsJacobsthalBound k (polynomialLength E k) := by
  obtain ⟨E, hE, hweight⟩ := primeBlock_weighted_uniform
  refine ⟨E, hE, ?_⟩
  intro k
  let m := binDepth k + 2
  let H := 2^((20*E+88)*baseLog k)
  apply isBound_of_variable_blocks k m E (budgetDenominator k) H
    (binOrder E k) (budgetNumerator k) hE (budgetDenominator_pos k)
    (binOrder_odd E k) (budgetNumerator_sum k) (binOrder_budget_power E k)
  intro P hP hcard
  refine ⟨primeBlock (binDepth k) P, primeBlock_prime _ _ hP,
    primeBlock_disjoint _ _, primeBlock_cover _ _, ?_, ?_⟩
  · intro i
    exact hweight k P hP hcard i
  · exact primeBlock_variable_choices_le E k P hP hcard

/-- The interval length is at most a single dyadic power with an exponent
linear in `log₂(k+2)`. -/
lemma polynomialLength_le_power (E k : ℕ) :
    polynomialLength E k ≤ 2^((24*E+98)*baseLog k) := by
  let m := binDepth k+2
  let n := baseLog k
  let H := 2^((20*E+88)*n)
  have hn : 0 < n := baseLog_pos k
  have hm : m ≤ 4*n := binDepth_add_two_le k
  have hEpow : 2*E ≤ 2^(E+1) := by
    have h : E ≤ 2^E := Nat.lt_two_pow_self.le
    rw [pow_succ]
    nlinarith
  have hmPow : m+2 ≤ 2^(m+1) := Nat.lt_two_pow_self
  have hH : 1 ≤ H := Nat.two_pow_pos _
  have hT : (m+1)*H+1 ≤ 2^(m+1+(20*E+88)*n) := by
    calc
      _ ≤ (m+2)*H := by nlinarith
      _ ≤ 2^(m+1)*H := Nat.mul_le_mul_right H hmPow
      _ = 2^(m+1+(20*E+88)*n) := by
        dsimp [H]
        exact (pow_add (2 : ℕ) (m+1) ((20*E+88)*n)).symm
  have hexp : (E+2)*m + (20*E+88)*n + 2 ≤ (24*E+98)*n := by
    have hprod : (E+2)*m ≤ (E+2)*(4*n) := Nat.mul_le_mul_left _ hm
    nlinarith
  calc
    polynomialLength E k = 2 * (2*E)^m * ((m+1)*H+1) := rfl
    _ ≤ 2 * (2^(E+1))^m * 2^(m+1+(20*E+88)*n) := by gcongr
    _ = 2^((E+2)*m + (20*E+88)*n + 2) := by
      calc
        _ = (2 : ℕ)^1 * 2^((E+1)*m) * 2^(m+1+(20*E+88)*n) := by rw [pow_mul]; simp
        _ = 2^(1 + (E+1)*m + (m+1+(20*E+88)*n)) := by rw [← pow_add, ← pow_add]
        _ = _ := by congr 1; ring
    _ ≤ 2^((24*E+98)*n) := Nat.pow_le_pow_right (by decide) hexp

/-- For `k ≥ 2`, the dyadic base logarithm can be replaced by `(k+1)^2`. -/
lemma two_pow_baseLog_le_square (k : ℕ) (hk : 2 ≤ k) :
    2^(baseLog k) ≤ (k+1)^2 := by
  have hlog : (2 : ℕ)^(Nat.log 2 (k+2)) ≤ k+2 :=
    Nat.pow_log_le_self 2 (by omega)
  calc
    2^(baseLog k) = 2^(Nat.log 2 (k+2))*2 := by simp [baseLog, pow_succ]
    _ ≤ (k+2)*2 := Nat.mul_le_mul_right 2 hlog
    _ ≤ (k+1)^2 := by nlinarith

/-- **Fixed-polynomial interval bound.**  For one natural exponent `C`, every
interval of `(k+1)^C` consecutive integers contains an integer coprime to
any positive modulus with at most `k` prime factors. -/
theorem polynomial_interval_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, IsJacobsthalBound k ((k+1)^C) := by
  obtain ⟨E, hE, hbound⟩ := exists_polynomial_length_interval
  let C := 2*(24*E+98)
  have hC : 0 < C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  intro k
  apply (bound_iff_function_le _ _).mpr
  by_cases hk0 : k = 0
  · subst k
    simp [function_zero]
  · by_cases hk1 : k = 1
    · subst k
      rw [function_one]
      have hpow : (2 : ℕ)^1 ≤ 2^C :=
        Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ C)
      simpa using hpow
    · have hk2 : 2 ≤ k := by omega
      have hnat : jacobsthalFunction k ≤ 2^((24*E+98)*baseLog k) :=
        (Nat.sInf_le (hbound k)).trans (polynomialLength_le_power E k)
      calc
        jacobsthalFunction k ≤ 2^((24*E+98)*baseLog k) := hnat
        _ = (2^(baseLog k))^(24*E+98) := by
          rw [← pow_mul]
          congr 1
          ring
        _ ≤ ((k+1)^2)^(24*E+98) := Nat.pow_le_pow_left (two_pow_baseLog_le_square k hk2) _
        _ = (k+1)^C := by
          dsimp [C]
          rw [← pow_mul]

/-- **Fixed-polynomial function bound**, uniform for every natural `k`. -/
theorem polynomial_function_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, jacobsthalFunction k ≤ (k+1)^C := by
  obtain ⟨C, hC, hbound⟩ := polynomial_interval_bound
  exact ⟨C, hC, fun k ↦ Nat.sInf_le (hbound k)⟩

/-- Conventional `O(k^C)` form for positive `k`, with an explicit
multiplicative constant in terms of the exponent. -/
theorem polynomial_standard_bound :
    ∃ D C : ℕ, 0 < D ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      jacobsthalFunction k ≤ D * k^C := by
  obtain ⟨C, hC, hbound⟩ := polynomial_function_bound
  refine ⟨2^C, C, Nat.two_pow_pos _, hC, ?_⟩
  intro k hk
  calc
    jacobsthalFunction k ≤ (k+1)^C := hbound k
    _ ≤ (2*k)^C := Nat.pow_le_pow_left (by omega) _
    _ = 2^C * k^C := mul_pow _ _ _

/-- The fixed-polynomial bound in logarithmic exponential notation. -/
theorem polynomial_exp_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
      (jacobsthalFunction k : ℝ) ≤ Real.exp (A * Real.log ((k : ℝ)+1)) := by
  obtain ⟨C, hC, hbound⟩ := polynomial_function_bound
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  intro k
  have hreal : (jacobsthalFunction k : ℝ) ≤ ((k : ℝ)+1)^C := by
    exact_mod_cast hbound k
  calc
    (jacobsthalFunction k : ℝ) ≤ ((k : ℝ)+1)^C := hreal
    _ = Real.exp ((C : ℝ) * Real.log ((k : ℝ)+1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < (k : ℝ)+1)]

end Erdos970Variable
