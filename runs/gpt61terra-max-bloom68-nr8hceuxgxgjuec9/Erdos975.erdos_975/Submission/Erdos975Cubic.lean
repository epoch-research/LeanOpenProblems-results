import Submission.Erdos975Diagnostic
import Submission.Erdos975Pairing
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# An explicit irreducible cubic instance of Erdős 975

All results in this file are independent of the admitted conjecture.  The
necessary-condition theorem takes the conjecture itself as an explicit input.
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975Cubic

/-- The Selmer cubic satisfies the hypotheses in the specification. -/
theorem admissible :
    (X ^ 3 - X - 1 : ℤ[X]).natDegree ≠ 0 ∧
    Irreducible (X ^ 3 - X - 1 : ℤ[X]) ∧
    (∀ᶠ z : ℤ in atTop, 1 ≤ (X ^ 3 - X - 1 : ℤ[X]).eval z) :=
  Erdos975Diagnostic.selmer_admissible 3 (by omega)

/-- The discriminant of the Selmer cubic is the squarefree integer `-23`. -/
theorem cubic_discriminant : (X ^ 3 - X - 1 : ℤ[X]).discr = -23 := by
  have hdeg := Erdos975Diagnostic.selmer_natDegree 3 (by omega)
  have hne : (X ^ 3 - X - 1 : ℤ[X]) ≠ 0 := by
    intro h
    simp [h] at hdeg
  have hd : (X ^ 3 - X - 1 : ℤ[X]).degree = 3 := by
    rw [Polynomial.degree_eq_natDegree hne, hdeg]
    norm_num
  rw [Polynomial.discr_of_degree_eq_three hd]
  norm_num [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one]

/-- The truncated integer value equals the natural subtraction. -/
theorem nat_cubic_toNat (n : ℕ) :
    (((n : ℤ) ^ 3 - n - 1).toNat) = n ^ 3 - n - 1 := by
  have hp : n ≤ n ^ 3 := by
    obtain rfl | hn := n.eq_zero_or_pos
    · simp
    · simpa using (pow_le_pow_right₀ (by omega : (1 : ℕ) ≤ n) (show 1 ≤ 3 by omega))
  have hcast : (n : ℤ) ^ 3 - n = ((n ^ 3 - n : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hp]
    simp
  rw [hcast]
  simp

/-- At integral indices the summatory function is the ordinary divisor sum. -/
theorem cubic_sum_nat (N : ℕ) :
    Erdos975.Erdos975Sum (X ^ 3 - X - 1 : ℤ[X]) N =
      ∑ n ≤ N, ((n ^ 3 - n - 1).divisors.card : ℝ) := by
  rw [Erdos975Diagnostic.sum_as_divisor_card]
  simp only [Nat.floor_natCast, eval_sub, eval_pow, eval_X, eval_one,
    nat_cubic_toNat]

/-- The real-parameter limit is equivalent to this concrete natural-index limit. -/
theorem cubic_limit_iff (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (X ^ 3 - X - 1 : ℤ[X]) x /
      (x * log x)) atTop (𝓝 c) ↔
    Tendsto (fun N : ℕ ↦ (∑ n ≤ N, ((n ^ 3 - n - 1).divisors.card : ℝ)) /
      ((N : ℝ) * log N)) atTop (𝓝 c) := by
  rw [Erdos975Diagnostic.real_tendsto_iff_nat]
  simp only [cubic_sum_nat]

/-- The natural truncation of the Selmer cubic. -/
def value (n : ℕ) : ℕ := n ^ 3 - n - 1

/-- The small-divisor component at cutoff `x`. -/
def small (x n : ℕ) : ℕ := ((value n).divisors.filter (fun d ↦ d ≤ x)).card

/-- Divisors in the fixed band `(x,x²]`. -/
def band (x n : ℕ) : ℕ := ((value n).divisors.filter (fun d ↦ x < d ∧ d ≤ x ^ 2)).card

/-- Small complements of band divisors; this is the finite switching error. -/
def switchError (x n : ℕ) : ℕ :=
  ((value n).divisors.filter
    (fun r ↦ r ≤ x ∧ x < value n / r ∧ value n / r ≤ x ^ 2)).card

/-- An exact, unconditional cubic divisor decomposition including all
exceptional and complementary-divisor terms. -/
theorem cubic_fixed_band_exact (x : ℕ) (hx : 0 < x) :
    (∑ n ≤ x, (value n).divisors.card) +
      2 * (∑ n ∈ (Finset.Iic x).filter (fun n ↦ value n ≤ x * x), small x n) +
      (∑ n ≤ x, switchError x n) =
    2 * (∑ n ≤ x, small x n) + (∑ n ≤ x, band x n) +
      ∑ n ∈ (Finset.Iic x).filter (fun n ↦ value n ≤ x * x), (value n).divisors.card := by
  have hcap : ∀ n ∈ Finset.Iic x, value n < x * (x ^ 2 + 1) := by
    intro n hn
    have hnx : n ≤ x := Finset.mem_Iic.mp hn
    have hp : n ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hnx 3
    have hs : value n ≤ n ^ 3 := by
      dsimp [value]
      omega
    have hx3 : x ^ 3 < x * (x ^ 2 + 1) := by nlinarith
    exact lt_of_le_of_lt (hs.trans hp) hx3
  simpa only [small, band, switchError] using
    Erdos975Pairing.finite_fixed_band_identity (Finset.Iic x) value x (x ^ 2) hcap

/-- Divisors of the cubic value at most the input itself. -/
def diagonalSmall (n : ℕ) : ℕ :=
  ((value n).divisors.filter (fun d ↦ d ≤ n)).card

/-- Divisors whose two complementary factors both exceed the input. -/
def diagonalMiddle (n : ℕ) : ℕ :=
  ((value n).divisors.filter (fun d ↦ n < d ∧ n < value n / d)).card

/-- The cubic value exceeds the square of its input for every `n ≥ 2`. -/
theorem cubic_value_gt_square (n : ℕ) (hn : 2 ≤ n) : n * n < value n := by
  have hmul : 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn
  have hsq : n + 2 ≤ n ^ 2 := by nlinarith
  have hpow : n ^ 2 + n + 1 < n ^ 3 := by nlinarith
  dsimp [value]
  rw [← pow_two]
  omega

/-- Exact divisor pairing at the moving cutoff `n`, including `n = 0, 1`. -/
theorem cubic_diagonal_partition (n : ℕ) :
    (value n).divisors.card = 2 * diagonalSmall n + diagonalMiddle n := by
  by_cases hn : 2 ≤ n
  · exact Erdos975Pairing.divisor_pair_partition (value n) n (cubic_value_gt_square n hn)
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [value, diagonalSmall, diagonalMiddle]

/-- The diagonal decomposition summed to an arbitrary natural cutoff. -/
theorem cubic_sum_diagonal_partition (x : ℕ) :
    (∑ n ≤ x, (value n).divisors.card) =
      2 * (∑ n ≤ x, diagonalSmall n) + (∑ n ≤ x, diagonalMiddle n) := by
  calc
    _ = ∑ n ≤ x, (2 * diagonalSmall n + diagonalMiddle n) := by
      apply Finset.sum_congr rfl
      intro n _
      exact cubic_diagonal_partition n
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- The integer quotient of the cubic value by its input. -/
theorem cubic_diagonal_quotient (n : ℕ) (hn : 2 ≤ n) :
    value n / n = n ^ 2 - 2 := by
  have hsq : 2 ≤ n ^ 2 := by nlinarith
  have hsub : n ^ 2 - 2 + 2 = n ^ 2 := Nat.sub_add_cancel hsq
  have hpow : n + 1 ≤ n ^ 3 := by nlinarith
  have hval : value n + n + 1 = n ^ 3 := by
    dsimp [value]
    omega
  have hlo : (n ^ 2 - 2) * n < value n := by nlinarith
  have hhi : value n < (n ^ 2 - 2 + 1) * n := by nlinarith
  exact Nat.div_eq_of_lt_le (le_of_lt hlo) hhi

/-- The cubic diagonal middle range is exactly `n < d ≤ n² - 2`. -/
theorem cubic_diagonal_middle_range (n : ℕ) (hn : 2 ≤ n) :
    diagonalMiddle n =
      ((value n).divisors.filter (fun d ↦ n < d ∧ d ≤ n ^ 2 - 2)).card := by
  dsimp [diagonalMiddle]
  congr 1
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd, hlo, hmid⟩
    have hdvd : d ∣ value n := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := by omega
    have hprod : d * (value n / d) = value n := Nat.mul_div_cancel' hdvd
    have hmul : d * n < value n := by
      have := Nat.mul_lt_mul_of_pos_left hmid hdpos
      omega
    have hle : d ≤ value n / n := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    rw [cubic_diagonal_quotient n hn] at hle
    exact ⟨hd, hlo, hle⟩
  · rintro ⟨hd, hlo, hhi⟩
    have hdvd : d ∣ value n := (Nat.mem_divisors.mp hd).1
    have hprod : d * (value n / d) = value n := Nat.mul_div_cancel' hdvd
    have hsq : 2 ≤ n ^ 2 := by nlinarith
    have hsub : n ^ 2 - 2 + 2 = n ^ 2 := Nat.sub_add_cancel hsq
    have hpow : n + 1 ≤ n ^ 3 := by nlinarith
    have hval : value n + n + 1 = n ^ 3 := by
      dsimp [value]
      omega
    have hmax : (n ^ 2 - 2) * n < value n := by nlinarith
    have hle : d * n ≤ (n ^ 2 - 2) * n := Nat.mul_le_mul_right n hhi
    have hmid : n < value n / d := by
      by_contra! hcontra
      have hnot := Nat.mul_le_mul_left d hcontra
      nlinarith
    exact ⟨hd, hlo, hmid⟩

/-- The cubic existence statement is a necessary consequence of the full one. -/
theorem necessary_condition (h : type_of% @Erdos975.erdos_975) :
    ∃ c > (0 : ℝ), Tendsto
      (fun N : ℕ ↦ (∑ n ≤ N, ((n ^ 3 - n - 1).divisors.card : ℝ)) /
        ((N : ℝ) * log N)) atTop (𝓝 c) := by
  obtain ⟨c, hc, ht⟩ := h (X ^ 3 - X - 1) admissible.1 admissible.2.1 admissible.2.2
  exact ⟨c, hc, (cubic_limit_iff c).1 ht⟩

#print axioms cubic_discriminant
#print axioms admissible
#print axioms cubic_limit_iff
#print axioms cubic_fixed_band_exact
#print axioms cubic_value_gt_square
#print axioms cubic_diagonal_partition
#print axioms cubic_sum_diagonal_partition
#print axioms cubic_diagonal_quotient
#print axioms cubic_diagonal_middle_range
#print axioms necessary_condition

end Erdos975Cubic
