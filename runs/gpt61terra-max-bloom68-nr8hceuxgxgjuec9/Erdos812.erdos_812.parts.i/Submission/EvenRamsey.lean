import Submission.Exponential
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A linear improvement to the even-index exponential lower bound

The counting criterion from `Submission.Exponential` gives a factor growing
linearly with `m` in the lower bound for `R(2m)`.  The only factorial
estimates used here are elementary: the middle binomial coefficient is at
most `4^m`, and the product from `m+1` to `2m` is at least `m^m`.
-/

open Combinatorics

namespace EvenRamsey

/-- The elementary bound `m^m ≤ 4^m * m!`. -/
theorem pow_self_le_four_pow_mul_factorial (m : ℕ) :
    m ^ m ≤ 4 ^ m * m.factorial := by
  have hdesc := Nat.pow_sub_le_descFactorial (2 * m) m
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hchoose : Nat.choose (2 * m) m ≤ 4 ^ m := by
    have hc := Nat.choose_le_two_pow (2 * m) m
    have hpow : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
      rw [pow_mul]
      norm_num
    rwa [hpow]
  calc
    m ^ m ≤ (m + 1) ^ m := Nat.pow_le_pow_left (by omega) _
    _ ≤ m.factorial * Nat.choose (2 * m) m := hdesc
    _ ≤ m.factorial * 4 ^ m := Nat.mul_le_mul_left _ hchoose
    _ = 4 ^ m * m.factorial := Nat.mul_comm _ _

/-- The product `(m+1)⋯(2m)` is at least `m^m`. -/
theorem factorial_mul_pow_le_factorial_two_mul (m : ℕ) :
    m.factorial * m ^ m ≤ (2 * m).factorial := by
  calc
    m.factorial * m ^ m ≤ m.factorial * (m + 1) ^ m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ (m + m).factorial := Nat.factorial_mul_pow_le_factorial
    _ = (2 * m).factorial := by congr 1; omega

/-- A useful factorial bound with no divisions. -/
theorem pow_two_mul_le_four_pow_mul_factorial (m : ℕ) :
    m ^ (2 * m) ≤ 4 ^ m * (2 * m).factorial := by
  calc
    m ^ (2 * m) = m ^ m * m ^ m := by rw [two_mul, pow_add]
    _ ≤ (4 ^ m * m.factorial) * m ^ m :=
      Nat.mul_le_mul_right _ (pow_self_le_four_pow_mul_factorial m)
    _ = 4 ^ m * (m.factorial * m ^ m) := by ac_rfl
    _ ≤ 4 ^ m * (2 * m).factorial :=
      Nat.mul_le_mul_left _ (factorial_mul_pow_le_factorial_two_mul m)

/-- A division-free formula for the number of pairs of `2m` elements. -/
theorem choose_two_mul (m : ℕ) :
    Nat.choose (2 * m) 2 = m * (2 * m - 1) := by
  rw [Nat.choose_two_right]
  calc
    2 * m * (2 * m - 1) / 2 = (m * (2 * m - 1)) * 2 / 2 := by congr 1; ring
    _ = m * (2 * m - 1) := by simp

/-- The exponent left over in the probabilistic estimate is strictly smaller
than the number of edges of a `2m`-clique. -/
theorem even_count_exponent_gap (m : ℕ) (hm : 2 ≤ m) :
    1 + 2 * m + (m - 2) * (2 * m) < Nat.choose (2 * m) 2 := by
  rw [choose_two_mul]
  have hsub : m - 2 + 2 = m := Nat.sub_add_cancel hm
  have hsub' : 2 * m - 1 + 1 = 2 * m := by omega
  nlinarith

/-- The union-bound criterion holds at `m * 2^(m-2)`. -/
theorem count_at_linear_even (m : ℕ) (hm : 2 ≤ m) :
    2 * Nat.choose (m * 2 ^ (m - 2)) (2 * m) < 2 ^ Nat.choose (2 * m) 2 := by
  let M := m * 2 ^ (m - 2)
  have hfact := pow_two_mul_le_four_pow_mul_factorial m
  have hchoose : Nat.choose M (2 * m) * (2 * m).factorial ≤ M ^ (2 * m) := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] using
      Nat.descFactorial_le_pow M (2 * m)
  have hfour : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
    rw [pow_mul]
    norm_num
  have hpow : 2 * 4 ^ m * 2 ^ ((m - 2) * (2 * m)) <
      2 ^ Nat.choose (2 * m) 2 := by
    calc
      2 * 4 ^ m * 2 ^ ((m - 2) * (2 * m)) =
          2 ^ (1 + 2 * m + (m - 2) * (2 * m)) := by
            rw [hfour, pow_add, pow_add]
            simp
      _ < 2 ^ Nat.choose (2 * m) 2 :=
        Nat.pow_lt_pow_right (by decide) (even_count_exponent_gap m hm)
  have hpower_bound : 2 * M ^ (2 * m) ≤
      (2 * 4 ^ m * 2 ^ ((m - 2) * (2 * m))) * (2 * m).factorial := by
    calc
      2 * M ^ (2 * m) =
          (2 * 2 ^ ((m - 2) * (2 * m))) * m ^ (2 * m) := by
            simp only [M, mul_pow, pow_mul]
            ring
      _ ≤ (2 * 2 ^ ((m - 2) * (2 * m))) * (4 ^ m * (2 * m).factorial) :=
        Nat.mul_le_mul_left _ hfact
      _ = (2 * 4 ^ m * 2 ^ ((m - 2) * (2 * m))) * (2 * m).factorial := by ring
  change 2 * Nat.choose M (2 * m) < 2 ^ Nat.choose (2 * m) 2
  apply Nat.lt_of_mul_lt_mul_right (a := (2 * m).factorial)
  calc
    (2 * Nat.choose M (2 * m)) * (2 * m).factorial =
        2 * (Nat.choose M (2 * m) * (2 * m).factorial) := by ring
    _ ≤ 2 * M ^ (2 * m) := Nat.mul_le_mul_left 2 hchoose
    _ ≤ (2 * 4 ^ m * 2 ^ ((m - 2) * (2 * m))) * (2 * m).factorial := hpower_bound
    _ < 2 ^ Nat.choose (2 * m) 2 * (2 * m).factorial :=
      Nat.mul_lt_mul_of_pos_right hpow (Nat.factorial_pos _)

/-- An exact integer lower bound, obtained directly from the counting criterion. -/
theorem linear_even_lt_ramsey (m : ℕ) (hm : 2 ≤ m) :
    m * 2 ^ (m - 2) < hypergraphRamsey 2 (2 * m) :=
  ExponentialRamsey.ramsey_gt_of_count _ _ (count_at_linear_even m hm)

/-- The even-index Ramsey numbers exceed `(m / 4) * 2^m` for every `m ≥ 2`. -/
theorem linear_even_real_lt_ramsey (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℝ) / 4) * 2 ^ m < (hypergraphRamsey 2 (2 * m) : ℝ) := by
  have hpow : (2 : ℝ) ^ m = 4 * 2 ^ (m - 2) := by
    calc
      (2 : ℝ) ^ m = 2 ^ ((m - 2) + 2) := by rw [Nat.sub_add_cancel hm]
      _ = 4 * 2 ^ (m - 2) := by rw [pow_add]; norm_num; ring
  calc
    ((m : ℝ) / 4) * 2 ^ m = ((m * 2 ^ (m - 2) : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hpow]
      ring
    _ < (hypergraphRamsey 2 (2 * m) : ℝ) := by
      exact_mod_cast linear_even_lt_ramsey m hm

/-- The even Ramsey numbers, normalized by `2^m`, tend to infinity. -/
theorem normalized_even_tendsto_atTop :
    Filter.Tendsto (fun m : ℕ =>
      (hypergraphRamsey 2 (2 * m) : ℝ) / (2 : ℝ) ^ m)
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro C
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * C)
  refine Filter.eventually_atTop.mpr ⟨max M 2, ?_⟩
  intro m hm
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hmM' : (M : ℝ) ≤ m := by exact_mod_cast hmM
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  have hlinear : (m : ℝ) / 4 <
      (hypergraphRamsey 2 (2 * m) : ℝ) / (2 : ℝ) ^ m :=
    (lt_div_iff₀ hpos).2 (linear_even_real_lt_ramsey m hm2)
  linarith

#print axioms pow_self_le_four_pow_mul_factorial
#print axioms factorial_mul_pow_le_factorial_two_mul
#print axioms pow_two_mul_le_four_pow_mul_factorial
#print axioms even_count_exponent_gap
#print axioms count_at_linear_even
#print axioms linear_even_lt_ramsey
#print axioms linear_even_real_lt_ramsey
#print axioms normalized_even_tendsto_atTop

end EvenRamsey
