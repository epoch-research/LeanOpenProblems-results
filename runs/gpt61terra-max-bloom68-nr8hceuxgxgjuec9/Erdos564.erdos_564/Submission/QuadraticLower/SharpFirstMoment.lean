import Submission.QuadraticLower.Counting

/-!
# A sharpened first-moment lower bound for three-uniform Ramsey numbers

This is still a single-exponential bound and does not settle Erdős problem 564.
-/

namespace QuadraticLower

/-- The almost-optimal exponent supplied by a direct first-moment argument. -/
def firstMomentExponent (n : ℕ) : ℕ := (Nat.choose n 3 - 2) / n

/-- The exponent used by the union bound is below the number of triples. -/
theorem firstMomentExponent_bound (n : ℕ) (hn : 4 ≤ n) :
    1 + firstMomentExponent n * n < Nat.choose n 3 := by
  have hchoose : 2 ≤ Nat.choose n 3 := by
    have h := Nat.choose_le_choose 3 hn
    norm_num at h
    omega
  have hdiv := Nat.div_mul_le_self (Nat.choose n 3 - 2) n
  dsimp [firstMomentExponent]
  omega

/-- These parameters satisfy the finite first-moment criterion. -/
theorem sharp_first_moment (n : ℕ) (hn : 4 ≤ n) :
    2 * Nat.choose (2 ^ firstMomentExponent n) n < 2 ^ Nat.choose n 3 := by
  calc
    2 * Nat.choose (2 ^ firstMomentExponent n) n
        ≤ 2 * (2 ^ firstMomentExponent n) ^ n :=
          Nat.mul_le_mul_left 2 (Nat.choose_le_pow _ _)
    _ = 2 ^ (1 + firstMomentExponent n * n) := by
      rw [← pow_mul, pow_add]
      simp
    _ < 2 ^ Nat.choose n 3 :=
      Nat.pow_lt_pow_right (by norm_num) (firstMomentExponent_bound n hn)

/-- A sharpened, explicit quadratic-exponential bound. -/
theorem hypergraphRamsey_three_first_moment_lower (n : ℕ) (hn : 4 ≤ n) :
    (2 : ℕ) ^ firstMomentExponent n < Combinatorics.hypergraphRamsey 3 n :=
  ramsey_three_gt_of_first_moment _ n (sharp_first_moment n hn)

private theorem cube_lt_twice_descFactorial (n : ℕ) (hn : 10 ≤ n) :
    n ^ 3 + 12 < 2 * (n * (n - 1) * (n - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hm : 8 ≤ m := by omega
  have hs : 64 ≤ m * m := by nlinarith
  have hc : 64 * m ≤ m ^ 3 := by
    have := Nat.mul_le_mul_right m hs
    nlinarith
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub, Nat.add_sub_cancel]
  nlinarith

/-- A simple asymptotically sharp expression below the first-moment exponent. -/
theorem shifted_quadratic_le_firstMomentExponent (n : ℕ) (hn : 4 ≤ n) :
    (n - 4) ^ 2 / 6 ≤ firstMomentExponent n := by
  have hchoose : n * (n - 1) * (n - 2) = 6 * Nat.choose n 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    norm_num [Nat.descFactorial_succ] at h
    nlinarith
  have hpoly : n * (n - 4) ^ 2 + 12 ≤ n * (n - 1) * (n - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : m + 4 - 1 = m + 3 := by omega
    have h2 : m + 4 - 2 = m + 2 := by omega
    rw [Nat.add_sub_cancel, h1, h2]
    nlinarith
  have hdiv := Nat.div_mul_le_self ((n - 4) ^ 2) 6
  have hdiv2 : 6 * (((n - 4) ^ 2 / 6) * n) ≤ n * (n - 4) ^ 2 := by
    have hh := Nat.mul_le_mul_right n hdiv
    nlinarith
  have hbound : 1 + ((n - 4) ^ 2 / 6) * n < Nat.choose n 3 := by nlinarith
  change (n - 4) ^ 2 / 6 ≤ (Nat.choose n 3 - 2) / n
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).2
  omega

/-- The first-moment bound with leading quadratic coefficient `1/6`. -/
theorem hypergraphRamsey_three_shifted_quadratic_lower (n : ℕ) (hn : 4 ≤ n) :
    (2 : ℕ) ^ ((n - 4) ^ 2 / 6) < Combinatorics.hypergraphRamsey 3 n := by
  exact (Nat.pow_le_pow_right (by norm_num)
    (shifted_quadratic_le_firstMomentExponent n hn)).trans_lt
    (hypergraphRamsey_three_first_moment_lower n hn)

/-- A convenient simple expression below the sharper exponent. -/
theorem quadratic_le_firstMomentExponent (n : ℕ) (hn : 10 ≤ n) :
    (n * n) / 12 ≤ firstMomentExponent n := by
  have hchoose : n * (n - 1) * (n - 2) = 6 * Nat.choose n 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    norm_num [Nat.descFactorial_succ] at h
    nlinarith
  have hpoly := cube_lt_twice_descFactorial n hn
  have hdiv := Nat.div_mul_le_self (n * n) 12
  have hdiv2 : 12 * (((n * n) / 12) * n) ≤ n ^ 3 := by
    have hh := Nat.mul_le_mul_right n hdiv
    nlinarith
  have hbound : 1 + ((n * n) / 12) * n < Nat.choose n 3 := by nlinarith
  change (n * n) / 12 ≤ (Nat.choose n 3 - 2) / n
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).2
  omega

/-- A simple numerical corollary of the first-moment lower bound. -/
theorem hypergraphRamsey_three_quadratic_lower_twelve (n : ℕ) (hn : 10 ≤ n) :
    (2 : ℕ) ^ ((n * n) / 12) < Combinatorics.hypergraphRamsey 3 n := by
  exact (Nat.pow_le_pow_right (by norm_num) (quadratic_le_firstMomentExponent n hn)).trans_lt
    (hypergraphRamsey_three_first_moment_lower n (by omega))

#print axioms firstMomentExponent_bound
#print axioms sharp_first_moment
#print axioms hypergraphRamsey_three_first_moment_lower
#print axioms shifted_quadratic_le_firstMomentExponent
#print axioms hypergraphRamsey_three_shifted_quadratic_lower
#print axioms quadratic_le_firstMomentExponent
#print axioms hypergraphRamsey_three_quadratic_lower_twelve

end QuadraticLower
